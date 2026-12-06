#!/usr/bin/env python3
"""Find an exact, successful main build checkpoint for unchanged build inputs."""
import json
import os
import re
import subprocess
from pathlib import Path

# Everything but these exact CI orchestration files must be byte-identical.
# In particular do not exclude .github/scripts wholesale: it includes the
# build recipe, source audit and manifest/coverage configuration.
CI_ONLY = frozenset({
    ".github/workflows/lean.yml",
    ".github/workflows/library-stage.yml",
    ".github/workflows/proof-check.yml",
    ".github/scripts/find-full-build-cache.py",
    ".github/scripts/publication/cache_restore.py",
    ".github/scripts/publication/verification/proof_pieces.py",
    ".github/scripts/publication/verification/scope.py",
    ".github/scripts/publication/verification/verify.py",
})
SHA = re.compile(r"[0-9a-f]{40}")
REPO = re.compile(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+")
ALL_JOB = "Nyll.All and Nyll / all"
SAVE = "Save reusable artifacts for the next job"


def unchanged(raw_diff):
    return all(os.fsdecode(path) in CI_ONLY for path in raw_diff.split(b"\0") if path)


def select(api, diff, repo, head, run_id, configuration, platform):
    route = f"repos/{repo}/actions"
    runs = api(f"{route}/workflows/lean.yml/runs", branch="main", status="completed", per_page=10)
    for run in runs.get("workflow_runs", []):
        sha, number, attempt = run.get("head_sha"), run.get("id"), run.get("run_attempt")
        if (not isinstance(sha, str) or not SHA.fullmatch(sha)
                or type(number) is not int or number <= 0 or number == run_id
                or type(attempt) is not int or attempt <= 0
                or run.get("head_branch") != "main" or run.get("status") != "completed"
                or run.get("event") not in ("push", "workflow_dispatch")
                or (run.get("head_repository") or {}).get("full_name") != repo
                or (run.get("repository") or {}).get("full_name") != repo
                or run.get("path") != ".github/workflows/lean.yml"):
            continue
        changed = diff(sha, head)
        if changed is None or not unchanged(changed):
            continue
        for prior in range(attempt, max(0, attempt - 3), -1):
            jobs = api(f"{route}/runs/{number}/attempts/{prior}/jobs", per_page=100)
            valid = [job for job in jobs.get("jobs", []) if
                     job.get("name") == ALL_JOB and job.get("run_id") == number
                     and job.get("run_attempt") == prior and job.get("head_sha") == sha
                     and job.get("status") == "completed" and job.get("conclusion") == "success"
                     and any(s.get("name") == SAVE and s.get("conclusion") == "success"
                             for s in job.get("steps", []))]
            if len(valid) != 1:
                continue
            key = f"proof-build-v4-{platform}-{configuration}-{sha}-{number}-{prior}-all"
            caches = api(f"{route}/caches", key=key, ref="refs/heads/main", per_page=10)
            if any(c.get("key") == key and c.get("ref") == "refs/heads/main"
                   and c.get("size_in_bytes", 0) > 0 for c in caches.get("actions_caches", [])):
                return key
    return ""


def api(route, **params):
    argv = ["gh", "api", "--method", "GET", route]
    for name, value in params.items():
        argv.extend(("-f", f"{name}={value}"))
    return json.loads(subprocess.check_output(argv, timeout=20))


def diff(old, new):
    # Require an ancestor of this checkout, not a detached force-pushed history.
    try:
        subprocess.run(["git", "merge-base", "--is-ancestor", old, new],
                       check=True, timeout=15, capture_output=True)
        return subprocess.check_output(
            ["git", "diff", "--no-renames", "--name-only", "-z", old, new, "--"], timeout=15)
    except (subprocess.CalledProcessError, subprocess.TimeoutExpired):
        return None


def main():
    e = os.environ
    key = ""
    if (e["GITHUB_REF"] == "refs/heads/main"
            and e["GITHUB_EVENT_NAME"] in ("push", "workflow_dispatch")
            and REPO.fullmatch(e["GITHUB_REPOSITORY"]) and SHA.fullmatch(e["GITHUB_SHA"])
            and re.fullmatch(r"[0-9a-f]{64}", e["CACHE_CONFIG_HASH"])
            and e["RUNNER_OS"] == "Linux" and e["RUNNER_ARCH"] == "X64"):
        try:
            key = select(api, diff, e["GITHUB_REPOSITORY"], e["GITHUB_SHA"],
                         int(e["GITHUB_RUN_ID"]), e["CACHE_CONFIG_HASH"], e["RUNNER_OS"])
        except (subprocess.SubprocessError, OSError, ValueError, TypeError):
            print("Checkpoint discovery unavailable; using the normal staged build.")
    print(f"Complete compatible main checkpoint: {key or 'none (normal staged build)'}")
    with Path(e["GITHUB_OUTPUT"]).open("a") as output:
        print(f"key={key}", file=output)


if __name__ == "__main__":
    main()
