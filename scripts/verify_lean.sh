#!/usr/bin/env bash
# Portable verification script for the 36-module Lean 4 formalization of
# Omega(N - p) = 27.
#
# Usage:
#   Standard Lake build (after `lake exe cache get`):
#     bash scripts/verify_lean.sh
#
#   Offline verification using an existing Mathlib `.lake/packages` cache:
#     LEAN_PACKAGES_ROOT=/path/to/.lake/packages bash scripts/verify_lean.sh
#
#   Clean cold rebuild in offline mode (clears local `.olean` cache first):
#     CLEAN=1 LEAN_PACKAGES_ROOT=/path/to/.lake/packages bash scripts/verify_lean.sh

set -euo pipefail

repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
lean_dir="$repo_root/lean"

echo "=== 1. Verifying 36-module source manifest (SHA256SUMS.omega27) ==="
(cd "$lean_dir" && sha256sum -c SHA256SUMS.omega27 > /dev/null)
echo "Manifest verified: $(sha256sum "$lean_dir/SHA256SUMS.omega27" | awk '{print $1}')"

if [[ -z "${LEAN_PACKAGES_ROOT:-}" ]]; then
  echo "=== 2. Building via Lake (standard online/cached mode) ==="
  cd "$repo_root"
  if [[ "${CLEAN:-0}" == "1" ]]; then
    lake clean
  fi
  lake build ConcreteOmega27Perron
  echo "=== Lake build complete ==="
  exit 0
fi

echo "=== 2. Building directly with lean against LEAN_PACKAGES_ROOT=$LEAN_PACKAGES_ROOT ==="
olean_dir="$repo_root/.olean"
if [[ "${CLEAN:-0}" == "1" ]]; then
  rm -rf "$olean_dir"
fi
mkdir -p "$olean_dir"

lp="$olean_dir"
for pkg in "$LEAN_PACKAGES_ROOT"/*; do
  if [[ -d "$pkg/.lake/build/lib/lean" ]]; then
    lp="$lp:$pkg/.lake/build/lib/lean"
  fi
done

modules=(
  KloostermanFourthMoment
  RootCountAndLineEquidist
  FixedURectangleDiscrepancy
  Lemma31AndCor32Concrete
  OneEdgeLineCount
  GoodStateAndLatticeBox
  ReflectedBlockConjugacy
  ConservativeMinorArcAssembly
  Proposition45OneEdge
  RootToIntegral2R
  RootFiberWalk
  ReturnMomentHistoryIdentity
  ReturnMomentOperatorBounds
  ReflectedOperatorWalkMoment
  ActiveSelectionExpansion
  CappedReturnMomentHistory
  CappedHistorySlotExpansion
  HighRankRowBound
  FirstExcessMemoryTail
  LowRankOperatorChain
  UnmodifiedEdgeContraction
  Proposition44Discharged
  ConcreteOmega27AnalyticIngredients
  ConcreteOmega27Dyad
  ConcreteOmega27WalkEnvelopes
  ConcreteOmega27RE1
  ConcreteOmega27MinorArc
  ConcreteOmega27RE2Parseval
  ConcreteOmega27RE2Mobius
  ConcreteOmega27RE2
  ConcreteOmega27AnalyticSources
  VaughanIdentity
  ConcreteOmega27TypeI
  ConcreteOmega27Theorem
  ConcreteOmega27SourceAudit
  ConcreteOmega27Perron
)

export LEAN_PATH="$lp"
for mod in "${modules[@]}"; do
  src="$lean_dir/$mod.lean"
  out="$olean_dir/$mod.olean"
  if [[ "$mod" == "ConcreteOmega27Perron" || ! -f "$out" || "$src" -nt "$out" ]]; then
    echo "=== Checking $mod.lean ==="
    if [[ "$mod" == "ConcreteOmega27Perron" ]]; then
      lean +leanprover/lean4:v4.30.0-rc2 -j1 -DmaxHeartbeats=200000 -DwarningAsError=true \
        --root="$lean_dir" -o "$out" "$src"
    else
      lean +leanprover/lean4:v4.30.0-rc2 -j1 -DmaxHeartbeats=200000 \
        --root="$lean_dir" -o "$out" "$src"
    fi
  fi
done
echo "=== All 36 modules verified ==="
