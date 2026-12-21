"""Partition captured review text, preserving source coordinates in a manifest."""

import argparse
import json
from pathlib import Path


def partition(snapshots, destination, limit):
    destination.mkdir()
    batches = []
    used = 0
    for snapshot in snapshots:
        line = column = 1
        with snapshot.open(encoding="utf-8", errors="surrogateescape", newline="") as source:
            pending = source.read(limit + 1)
            while pending:
                if not batches or used == limit:
                    batches.append([])
                    used = 0
                room = limit - used
                end = min(room, len(pending))
                if end < len(pending):
                    boundary = pending.rfind("\n", 0, end)
                    if boundary >= 0:
                        end = boundary + 1
                part = pending[:end]
                name = f"{len(batches)}-{len(batches[-1])}.txt"
                (destination / name).write_bytes(part.encode("utf-8", errors="surrogateescape"))
                batches[-1].append(dict(part=name, snapshot=str(snapshot.resolve()),
                                        line=line, column=column))
                line += part.count("\n")
                column = len(part.rsplit("\n", 1)[1]) + 1 if "\n" in part else column + end
                used += end
                pending = pending[end:] + source.read(end)
                if pending:
                    used = limit  # Start the continuation in a fresh batch.
    (destination / "manifest.json").write_text(json.dumps(batches, indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--batch-chars", type=int, default=24000)
    parser.add_argument("destination", type=Path)
    parser.add_argument("snapshots", nargs="+", type=Path)
    args = parser.parse_args()
    if args.batch_chars < 1:
        parser.error("--batch-chars must be positive")
    partition(args.snapshots, args.destination, args.batch_chars)
