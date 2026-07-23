import MarketDesign.Matching.Basic

/-!
# Stability

Stability of a one-to-one matching, following Agarwal & Budish, *Market Design*,
§2.3.1 ("Key Property: Stability"):

> A matching μ is said to be *stable* if no pair of agents who are not matched to
> each other in μ prefer to be matched to each other over their match in μ.
> Moreover, stability requires that no individual prefers to be unmatched to
> their match in μ.

Both clauses are captured below: `IndividuallyRational` (the second sentence)
and the absence of a `BlockingPair` (the first).
-/

namespace MarketDesign

variable {I J : Type*}

/-- `(i, j)` **blocks** `μ`: agent `i` strictly prefers `j` to their assigned
partner, and agent `j` strictly prefers `i` to theirs. Such a pair would rather
match with each other than accept `μ`. -/
def BlockingPair (PI : I → LinearOrder (Option J)) (PJ : J → LinearOrder (Option I))
    (μ : Matching I J) (i : I) (j : J) : Prop :=
  strictPref (PI i) (some j) (μ.toFun i) ∧ strictPref (PJ j) (some i) (μ.invFun j)

/-- **Individual rationality**: no agent strictly prefers being unmatched
(`none`) to the partner `μ` assigns them. -/
def IndividuallyRational (PI : I → LinearOrder (Option J))
    (PJ : J → LinearOrder (Option I)) (μ : Matching I J) : Prop :=
  (∀ i, weakPref (PI i) (μ.toFun i) none) ∧ (∀ j, weakPref (PJ j) (μ.invFun j) none)

/-- A matching is **stable** when it is individually rational and admits no
blocking pair. -/
def Stable (PI : I → LinearOrder (Option J)) (PJ : J → LinearOrder (Option I))
    (μ : Matching I J) : Prop :=
  IndividuallyRational PI PJ μ ∧ ∀ i j, ¬ BlockingPair PI PJ μ i j

end MarketDesign
