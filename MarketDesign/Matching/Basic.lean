import Mathlib.Order.Basic

/-!
# Matching environments (one-to-one, without transfers)

This module formalizes the one-to-one matching environment from
Agarwal & Budish, *Market Design*, §2.2–2.3 (see `doc/market-design.md`).

Design notes:
* Preferences are carried as **data** (`LinearOrder (Option _)` values), not as
  typeclass instances, so that a mechanism can quantify over and swap one
  agent's reported preference — precisely what strategy-proofness requires.
* We model **strict** preferences (linear orders, no indifference), matching the
  paper's stability and strategy-proofness results, which assume strictness.
* `Option J` encodes the outside option: `none` means "unmatched".
* The `invFun : J → Option I` seam is where a later many-to-one generalization
  (`J → Finset I` plus capacities) would attach.
-/

namespace MarketDesign

/-- A one-to-one matching between agents `I` and agents/objects `J`.

`toFun i = some j` means agent `i` is matched to `j`; `toFun i = none` means `i`
is unmatched. The `coherent` field forces the pairing to be a partial bijection,
which is exactly the one-to-one constraint (no agent matched to two partners). -/
structure Matching (I J : Type*) where
  /-- The partner (if any) of each agent on side `I`. -/
  toFun : I → Option J
  /-- The partner (if any) of each agent/object on side `J`. -/
  invFun : J → Option I
  /-- `i` is matched to `j` on one side iff `j` is matched to `i` on the other. -/
  coherent : ∀ (i : I) (j : J), toFun i = some j ↔ invFun j = some i

variable {α : Type*}

/-- `a` is **weakly preferred** to `b` under preference `p`.

Convention: greater in the linear order = more preferred, so `a ⪰ b` is `b ≤ a`. -/
def weakPref (p : LinearOrder α) (a b : α) : Prop :=
  letI := p; b ≤ a

/-- `a` is **strictly preferred** to `b` under preference `p` (`a ≻ b`). -/
def strictPref (p : LinearOrder α) (a b : α) : Prop :=
  letI := p; b < a

/-- A reported preference **profile**: each agent on side `I` reports a linear
  order over `Option J` (potential partners plus the outside option), and
  each agent on side `J` reports a linear order over `Option I`. -/
abbrev Profile (I J : Type*) : Type _ :=
  (I → LinearOrder (Option J)) × (J → LinearOrder (Option I))

end MarketDesign
