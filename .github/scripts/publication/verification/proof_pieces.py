#!/usr/bin/env python3
"""Bind the exact union of mandatory NanoDa proof pieces to one source revision."""

import hashlib
import json
from pathlib import Path
import sys


STAGES = ("build", "inventory", "selection", "export", "coverage", "nanoda")


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def partition_selectors(names, count):
    """Deterministic, balanced nonempty slices of the complete verified union."""
    require(2 <= count <= 16 and len(names) >= count, "Invalid selector partition size")
    require(all(names) and names == sorted(set(names)), "Expected a sorted unique selector union")
    return [names[i * len(names) // count:(i + 1) * len(names) // count]
            for i in range(count)]


def hash_file(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read_json(path):
    def unique(pairs):
        result = dict(pairs)
        require(len(result) == len(pairs), f"Duplicate JSON keys: {path.name}")
        return result
    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique)


def named_artifact(receipt, name):
    matches = [digest for path, digest in receipt["artifactSha256"].items()
               if Path(path).name == name]
    require(len(matches) == 1, f"Missing/ambiguous stage artifact {name}")
    return matches[0]


def check(root, count, source, run, attempt, matrix):
    indexes = range(1, count + 1)
    require(matrix == {"shard": ["all"], "phase": ["proof"], "proof_index": list(indexes)},
            "Unexpected proof matrix")
    expected = {f"proof-piece-{i}-{run}-{attempt}" for i in indexes}
    require({p.name for p in root.iterdir()} == expected, "Missing or extra proof piece receipts")
    identity = union_sha = chunks = None
    checked = 0
    for i in indexes:
        p = root / f"proof-piece-{i}-{run}-{attempt}"
        read = lambda name: read_json(p / name)
        sha = lambda name: hash_file(p / name)
        inp, final = read("inputs.json"), read("final.json")
        require(inp["sourceCommit"] == source and inp["phase"] == "proof" and inp["shard"] == "all"
                and inp["proofIndex"] == i and inp["proofShards"] == count
                and inp["moduleManifest"] == inp["fullModuleManifest"], "Wrong proof scope or commit")
        present_identity = (inp["leanVersion"], inp["fullModuleManifest"],
                            inp["exporter"]["commit"], inp["nanoda"]["commit"])
        require(inp["exporter"]["clean"] is True and inp["nanoda"]["clean"] is True,
                "Unclean tool checkout")
        if i == 1:
            identity = present_identity
            union_sha = sha("safe-union.txt")
            chunks = partition_selectors(
                (p / "safe-union.txt").read_text(encoding="utf-8").splitlines(), count)
        require(identity == present_identity and union_sha == sha("safe-union.txt"),
                "Different toolchain, manifest or selector universe")
        piece = (p / "safe-piece.txt").read_text(encoding="utf-8").splitlines()
        require(piece == chunks[i-1], "Proof selectors missing, duplicated, or misassigned")
        require(final["phasePassed"] is True and final["fullPassed"] is False
                and final["status"] == "phase_finished" and final["phase"] == "proof"
                and final["exitCode"] == 0 and final["proofIndex"] == i
                and final["proofShards"] == count and final["inputsSha256"] == sha("inputs.json")
                and final["unionSha256"] == union_sha and final["selectorSha256"] == sha("safe-piece.txt")
                and final["safeSelectedDeclarations"] == len(piece), "Invalid final proof receipt")
        stages = final["stages"]
        require(tuple(final["requiredStages"]) == STAGES
                and tuple(s["stage"] for s in stages) == STAGES
                and all(s["passed"] is True for s in stages), "Mandatory proof stages missing")
        for name in ("selection", "export", "nanoda"):
            receipt = read(name + ".json")
            bound = next(s for s in stages if s["stage"] == name)
            require(receipt["stage"] == name and receipt["passed"] is True
                    and receipt["exitCode"] == 0 and bound["sha256"] == sha(name + ".json"),
                    f"Unbound mandatory {name} receipt")
        selection, export, nano = read("selection.json"), read("export.json"), read("nanoda.json")
        require(named_artifact(selection, "safe-piece.txt") == sha("safe-piece.txt")
                and named_artifact(selection, "safe-union.txt") == union_sha,
                "Selection receipt mismatch")
        require(nano["checker"]["exportSha256"] == named_artifact(export, "selected.ndjson")
                and nano["checker"]["commit"] == inp["nanoda"]["commit"]
                and nano["checker"]["selectedDeclarations"] == len(piece)
                and nano["validation"]["strictThreeAxioms"] is True
                and nano["validation"]["checkedDeclarationsIncludingDependencies"] >= len(piece),
                "NanoDa receipt not bound to the expected strict export")
        checked += len(piece)
    print(f"PASS: {count} proof pieces cover all {checked} safe selectors exactly once; {source}")


if __name__ == "__main__":
    root, count, source, run, attempt, matrix = sys.argv[1:]
    check(Path(root), int(count), source, run, attempt, json.loads(matrix))
