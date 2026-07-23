import MarketDesign.Mechanism.Basic
import Mathlib.Logic.Function.Basic

/-!
# Strategy-proofness

Following Agarwal & Budish, *Market Design*, §2.3.1 ("Key Property:
Strategy-proof"):

> A mechanism is said to be *strategy-proof* (SP) if reporting truthfully is a
> dominant strategy.

We state this for the agents on side `I`: for every reported profile, every
agent `i`, and every possible misreport `P'i`, the partner `i` receives by
reporting truthfully is — judged by `i`'s **true** preference — at least as good
as the partner `i` would receive by deviating to `P'i` (the others' reports held
fixed via `Function.update`).

Strategy-proofness is a property of *any* mechanism. The fact that Gale–Shapley
deferred acceptance is strategy-proof only for the *proposing* side is a theorem
about that specific mechanism (a later phase), not part of this definition.
-/

namespace MarketDesign

variable {I J : Type*} [DecidableEq I]

/-- A mechanism `M` is **strategy-proof for side `I`**: truthful reporting is a
dominant strategy for every agent in `I`. -/
def StrategyProofForI (M : Mechanism I J) : Prop :=
  ∀ (P : Profile I J) (i : I) (P'i : LinearOrder (Option J)),
    weakPref (P.1 i)
      ((M P).toFun i)                                    -- truthful outcome for `i`
      ((M (Function.update P.1 i P'i, P.2)).toFun i)     -- outcome for `i` when deviating

end MarketDesign
