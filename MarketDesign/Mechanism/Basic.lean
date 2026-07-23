import MarketDesign.Matching.Basic

/-!
# Matching mechanisms

A (direct) matching mechanism maps a reported preference `Profile` to a
`Matching`. This is the object over which we state incentive properties such as
strategy-proofness (Agarwal & Budish, *Market Design*, §2.3).
-/

namespace MarketDesign

/-- A **matching mechanism**: a rule turning a reported preference profile into a
matching. It is an `abbrev` so that `M P` elaborates directly as function
application. -/
abbrev Mechanism (I J : Type*) : Type _ :=
  Profile I J → Matching I J

end MarketDesign
