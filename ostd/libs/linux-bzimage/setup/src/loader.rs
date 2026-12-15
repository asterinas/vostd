// SPDX-License-Identifier: MPL-2.0
use core::mem::MaybeUninit;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::{raw_ptr::MemContents, std_specs::iter::IteratorSpec};
use xmas_elf::program::{ProgramHeader64 as Header64, Type as ProgramType};

#[cfg(verus_keep_ghost)]
use crate::{
    loader_specs::xmas_elf::{
        elf_parse_no_unwind, elf_parse_result, elf_program_headers, elf_program_headers_readable,
        program_load_bytes, program_load_data_readable,
    },
    x86::{AllocationState, BootAllocator},
};

use xmas_elf::program::{ProgramHeader, SegmentData};

/// Load the kernel ELF payload to memory.
#[verus_spec(
    with Tracked(allocator): Tracked<&mut BootAllocator>,
        Tracked(loaded): Tracked<&mut Ghost<Seq<Option<LoadedSegment>>>>,
    requires
        elf_parse_no_unwind(file),
        elf_parse_result(file) matches Ok(elf) && {
            &&& elf_program_headers_readable(&elf)
            &&& allocation_after_load(elf_program_headers(&elf), elf.input@, old(allocator)@) is Some
        },
    ensures
        elf_parse_result(file) matches Ok(parsed) ==> {
            &&& allocation_after_load(elf_program_headers(&parsed), file@, old(allocator)@) == Some(final(allocator)@)
            &&& final(loaded)@.len() == elf_program_headers(&parsed).len()
            &&& forall|i: int| 0 <= i < final(loaded)@.len() ==>
                header_initialized(
                    elf_program_headers(&parsed)[i],
                    file@,
                    #[trigger] final(loaded)@[i],
                )
        },
)]
pub(crate) fn load_elf(file: &[u8]) {
    let elf = xmas_elf::ElfFile::new(file).unwrap();

    proof! {
        *loaded = Ghost(Seq::empty());
        assert(elf_program_headers(&elf)[0..] =~= elf_program_headers(&elf));
    }
    proof_decl! {
        let ghost end_state = allocation_after_load(elf_program_headers(&elf), file@, allocator@);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            elf_parse_result(file) == Ok(elf),
            elf.input@ == file@,
            elf_program_headers_readable(&elf),
            iter.iter.obeys_prophetic_iter_laws(),
            iter.seq() == elf_program_headers(&elf),
            end_state is Some,
            allocation_after_load(iter.seq()[iter.index()..], file@, allocator@) == end_state,
            loaded@.len() == iter.index(),
            forall|i: int| 0 <= i < loaded@.len() ==>
                header_initialized(elf_program_headers(&elf)[i], file@, #[trigger] loaded@[i]),
    ))]
    for ph in elf.program_iter() {
        proof! {
            let headers = elf_program_headers(&elf);
            let i = loaded@.len();
            assert(headers[i..][0] == ph);
            assert(headers[i..][1..] =~= headers[i + 1..]);
            lemma_failed_allocation(headers[i + 1..], file@);
        }
        let ProgramHeader::Ph64(program) = ph else {
            panic!(
                "[setup] Unexpected program header type! Asterinas should be 64-bit ELF binary."
            );
        };

        proof_decl! {
            let tracked mut segment = Ghost(None);
        }
        if program.get_type().unwrap() == xmas_elf::program::Type::Load {
            #[verus_spec(with Tracked(&mut *allocator), Tracked(&mut segment))]
            load_segment(&elf, program);
        }
        proof! {
            *loaded = Ghost(loaded@.push(segment@));
        }
    }
}

#[verus_spec(
    with Tracked(allocator): Tracked<&mut BootAllocator>,
        Tracked(loaded): Tracked<&mut Ghost<Option<LoadedSegment>>>,
    requires
        old(allocator)@.permits(program.physical_addr as usize, program.mem_size as usize),
        segment_range_fits(program),
        program.get_type() == Ok(ProgramType::Load),
        program_load_data_readable(&ProgramHeader::Ph64(program), file.input@),
        program.file_size <= program.mem_size,
    ensures
        final(allocator)@ == old(allocator)@.after_allocation(program.physical_addr as usize, program.mem_size as usize),
        final(loaded)@ matches Some(segment) && segment_initialized(program, file.input@, segment),
)]
fn load_segment(file: &xmas_elf::ElfFile, program: &xmas_elf::program::ProgramHeader64) {
    let SegmentData::Undefined(segment_data) = program.get_data(file).unwrap() else {
        panic!("[setup] Unexpected segment data type!");
    };

    #[verus_spec(with Tracked(&mut *allocator))]
    let dst_slice = crate::x86::alloc_at(program.physical_addr as usize, program.mem_size as usize);

    #[cfg(feature = "debug_print")]
    crate::println!(
        "[setup] Loading an ELF segment: addr={:#x}, size={:#x}",
        program.physical_addr,
        program.mem_size,
    );

    proof_decl! {
        let ghost base = dst_slice.as_ptr().addr();
    }
    let (left, right) = dst_slice.split_at_mut(program.file_size as usize);
    left.write_copy_of_slice(segment_data);
    right.write_filled(0);
    proof! {
        let contents = |slot: MaybeUninit<u8>| slot.mem_contents().value();
        assert forall|i: int| 0 <= i < left@.len() implies
            #[trigger] left@[i].mem_contents() == MemContents::Init(segment_data@[i]) by {
            assert(left@.map_values(contents)[i] == segment_data@[i]);
        }
        assert forall|i: int| 0 <= i < right@.len() implies
            #[trigger] right@[i].mem_contents() == MemContents::Init(0u8) by {
            assert(right@.map_values(contents)[i] == 0);
        }
        *loaded = Ghost(Some(LoadedSegment { base, bytes: dst_slice@ }));
    }
}

verus! {

/// The base of the allocated borrow and its contents after initialization.
pub ghost struct LoadedSegment {
    pub base: usize,
    pub bytes: Seq<MaybeUninit<u8>>,
}

pub open spec fn segment_range_fits(program: &Header64) -> bool {
    &&& program.physical_addr != 0
    &&& program.physical_addr + program.mem_size <= usize::MAX
    &&& program.mem_size <= isize::MAX
}

pub open spec fn allocation_step(
    state: Option<AllocationState>,
    header: ProgramHeader<'_>,
    input: Seq<u8>,
) -> Option<AllocationState> {
    match (state, header, header.get_type()) {
        (Some(current), ProgramHeader::Ph64(program), Ok(ProgramType::Load)) => {
            let addr = program.physical_addr as usize;
            let size = program.mem_size as usize;
            if segment_range_fits(program) && program.file_size <= program.mem_size
                && program_load_data_readable(&header, input) && current.permits(addr, size) {
                Some(current.after_allocation(addr, size))
            } else {
                None
            }
        },
        (_, ProgramHeader::Ph64(_), Ok(_)) => state,
        _ => None,
    }
}

/// Checks each header against the state left by the preceding allocations.
pub open spec fn allocation_after_load(
    headers: Seq<ProgramHeader<'_>>,
    input: Seq<u8>,
    state: AllocationState,
) -> Option<AllocationState> {
    headers.fold_left_alt(Some(state), |acc, header| allocation_step(acc, header, input))
}

pub open spec fn segment_initialized(
    program: &Header64,
    input: Seq<u8>,
    segment: LoadedSegment,
) -> bool {
    let loaded = segment.bytes;
    &&& segment.base == program.physical_addr
    &&& loaded.len() == program.mem_size
    &&& forall|i: int|
        0 <= i < loaded.len() ==> #[trigger] loaded[i].mem_contents() == MemContents::Init(
            if i < program.file_size {
                program_load_bytes(&ProgramHeader::Ph64(program), input)[i]
            } else {
                0u8
            },
        )
}

pub open spec fn header_initialized(
    header: ProgramHeader<'_>,
    input: Seq<u8>,
    loaded: Option<LoadedSegment>,
) -> bool {
    match header {
        ProgramHeader::Ph64(program) => {
            if header.get_type() == Ok(ProgramType::Load) {
                loaded matches Some(segment) && segment_initialized(program, input, segment)
            } else {
                loaded is None
            }
        },
        ProgramHeader::Ph32(_) => false,
    }
}

proof fn lemma_failed_allocation(headers: Seq<ProgramHeader<'_>>, input: Seq<u8>)
    ensures
        headers.fold_left_alt(None, |acc, header| allocation_step(acc, header, input)) is None,
    decreases headers.len(),
{
    if headers.len() > 0 {
        lemma_failed_allocation(headers[1..], input);
    }
}

} // verus!
