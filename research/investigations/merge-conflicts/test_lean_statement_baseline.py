#!/usr/bin/env python3
"""Check the original conflict paths on four merges in main's history."""

import subprocess


CASES = {
    "019a76df5497fd4f5fccd5b374b2ecbae4d56956": (
        "proof/Whitefoot/DescribeStatements.lean",
        "proof/Whitefoot/SafetyPremises.lean",
        "research/investigations/spec-redesign/LEAN-L8.md",
    ),
    "f6a3f59e634818b8ec4ad8c90b44280025f0bd10": (
        "proof/Whitefoot/DescribeStatements.lean",
        "proof/Whitefoot/RowActsStatements.lean",
    ),
    "6bb5c9ec3a4d68ea21c4e458a3de06fcba2e36ef": (
        "proof/Whitefoot/DescribeProof/Compose.lean",
    ),
    "51b452c723d92e5eb579cec4a4fbfed3af3445db": (
        "proof/Whitefoot/SafetyPremises.lean",
        "proof/Whitefoot/SafetyProof.lean",
    ),
}


def test_lean_statement_baseline():
    for merge, expected in CASES.items():
        result = subprocess.run(
            ["git", "merge-tree", "--write-tree", "--name-only", "--no-messages",
             f"{merge}^1", f"{merge}^2"],
            capture_output=True,
            text=True,
        )
        if result.returncode != 1:
            raise AssertionError(f"{merge}: expected a conflict, got exit {result.returncode}\n{result.stderr}")
        conflicted = set(result.stdout.splitlines()[1:])
        missing = sorted(set(expected) - conflicted)
        if missing:
            raise AssertionError(f"{merge}: expected conflicts in {', '.join(missing)}")


if __name__ == "__main__":
    test_lean_statement_baseline()
