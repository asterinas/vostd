.DEFAULT_GOAL := verify-x86

VERIFICATION_TARGETS := \
	ostd \

RUST_TARGETS := \
	x86_64-unknown-none \
	riscv64imac-unknown-none-elf \
	loongarch64-unknown-none-softfloat \
	aarch64-unknown-none-softfloat \

.PHONY: all verify $(VERIFICATION_TARGETS) verify-bzimage verify-x86 verify-riscv verify-loongarch verify-arm \
	fmt build doc clean verus verus-upgrade

$(VERIFICATION_TARGETS):
	cargo dv verify --package $@

all: $(addprefix verify-,$(RUST_TARGETS))

define verify_ostd
	@printf 'Verifying OSTD for %s\n\n' "$(1)"
	@cargo dv verify --package $(VERIFICATION_TARGETS) $(2) || { \
		status=$$?; \
		printf '\n[FAIL] OSTD verification for %s\n\n' "$(1)" >&2; \
		exit $$status; \
	}
	@printf '\n[PASS] OSTD verification for %s\n\n' "$(1)"
endef

verify:
	$(call verify_ostd,the default target)

verify-%:
	$(call verify_ostd,$*,--target $*)

# Short aliases.
verify-x86: verify-x86_64-unknown-none
verify-riscv: verify-riscv64imac-unknown-none-elf
verify-loongarch: verify-loongarch64-unknown-none-softfloat
verify-arm: verify-aarch64-unknown-none-softfloat

verify-bzimage:
	cargo dv verify --package linux-bzimage-builder --target x86_64-unknown-linux-gnu
	PAYLOAD_FILE=/dev/null cargo dv verify --package linux-bzimage-setup --target x86_64-unknown-none

fmt:
	cargo fmt --manifest-path dv/Cargo.toml --all
	cargo dv fmt

build:
	cargo dv build

doc:
	cargo dv build --package ostd -- --no-verify
	cargo dv doc --package ostd

verus:
	cargo dv bootstrap

verus-upgrade:
	cargo dv bootstrap --upgrade

clean:
	cargo clean
	rm -rf doc
