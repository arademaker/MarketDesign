import MarketDesign.Mechanism.DeferredAcceptance
import Mathlib.Data.Fintype.Option

/-!
# A worked 2×2 example of deferred acceptance

A concrete instance that validates the `deferredAcceptance` mechanism end to end
(and, indirectly, the definitions it builds on). Two workers `W = Fin 2`, two
firms `F = Fin 2`, with the classic "both workers want the same firm" conflict:

* both workers prefer `f₀ ≻ f₁ ≻ unmatched`;
* firm `f₀` prefers `w₁ ≻ w₀ ≻ unmatched`; firm `f₁` prefers `w₀ ≻ w₁`.

Running the worker-proposing algorithm: `w₀` and `w₁` both propose to `f₀`; `f₀`
holds `w₁` and rejects `w₀`; `w₀` then proposes to `f₁`. The result is the stable
matching `w₀–f₁`, `w₁–f₀`. The theorems below pin this down and are checked by
`decide` at build time, so they are genuine machine-verified computations.
-/

namespace MarketDesign.Example

open MarketDesign

/-- Build a `LinearOrder` from an injective rank into `ℕ`: bigger rank = more
preferred. -/
@[reducible] def ofRank {α : Type*} (rank : α → ℕ) (inj : Function.Injective rank) :
    LinearOrder α :=
  LinearOrder.lift' rank inj

abbrev W := Fin 2
abbrev F := Fin 2

/-- Worker `w₀`'s ranks over `Option F`: `f₀ ≻ f₁ ≻ unmatched`. -/
def wr0 : Option F → ℕ := fun o => match o with | none => 0 | some 0 => 2 | some 1 => 1
/-- Worker `w₁`'s ranks over `Option F`: `f₀ ≻ f₁ ≻ unmatched`. -/
def wr1 : Option F → ℕ := fun o => match o with | none => 0 | some 0 => 2 | some 1 => 1
/-- Firm `f₀`'s ranks over `Option W`: `w₁ ≻ w₀ ≻ unmatched`. -/
def fr0 : Option W → ℕ := fun o => match o with | none => 0 | some 0 => 1 | some 1 => 2
/-- Firm `f₁`'s ranks over `Option W`: `w₀ ≻ w₁ ≻ unmatched`. -/
def fr1 : Option W → ℕ := fun o => match o with | none => 0 | some 0 => 2 | some 1 => 1

theorem inj_wr0 : Function.Injective wr0 :=
  fun a b => (by decide : ∀ a b, wr0 a = wr0 b → a = b) a b
theorem inj_wr1 : Function.Injective wr1 :=
  fun a b => (by decide : ∀ a b, wr1 a = wr1 b → a = b) a b
theorem inj_fr0 : Function.Injective fr0 :=
  fun a b => (by decide : ∀ a b, fr0 a = fr0 b → a = b) a b
theorem inj_fr1 : Function.Injective fr1 :=
  fun a b => (by decide : ∀ a b, fr1 a = fr1 b → a = b) a b

@[reducible] def PI : W → LinearOrder (Option F) :=
  fun i => if i = 0 then ofRank wr0 inj_wr0 else ofRank wr1 inj_wr1

@[reducible] def PJ : F → LinearOrder (Option W) :=
  fun j => if j = 0 then ofRank fr0 inj_fr0 else ofRank fr1 inj_fr1

/-- The reported preference profile for the example. -/
def P : Profile W F := (PI, PJ)

/-- The matching computed by deferred acceptance on `P`. -/
def μ : Matching W F := deferredAcceptance P

-- The computed matching, machine-checked by `decide`.
example : μ.toFun 0 = some 1 := by decide   -- w₀ ↦ f₁
example : μ.toFun 1 = some 0 := by decide   -- w₁ ↦ f₀
example : μ.invFun 0 = some 1 := by decide  -- f₀ ↦ w₁
example : μ.invFun 1 = some 0 := by decide  -- f₁ ↦ w₀

/-!
## A second example exercising the outside option

The example above never touches the unmatched case: every agent ranks `none`
last. Here we engineer a worker who ends up **unmatched**, which forces the
`{none} ∪ …` / `max'` outside-option machinery to actually fire.

Same worker preferences as before (both prefer `f₀ ≻ f₁ ≻ unmatched`) and the
same `f₀` (prefers `w₁ ≻ w₀ ≻ unmatched`), but now firm `f₁` ranks
`unmatched ≻ w₀, w₁` — i.e. `f₁` finds **every** worker unacceptable.

Trace: `w₀` and `w₁` propose to `f₀`; `f₀` holds `w₁`, rejects `w₀`. `w₀` then
proposes to `f₁`, but `f₁` prefers being unmatched and rejects `w₀`. Now `w₀`
has no acceptable firm left, so it goes unmatched. Result: `w₀` unmatched,
`w₁–f₀`, and `f₁` unmatched.
-/

/-- Firm `f₁`'s ranks over `Option W` for the second market: `unmatched ≻ w₁ ≻ w₀`,
so `f₁` rejects every proposer in favour of the outside option. -/
def fr1' : Option W → ℕ := fun o => match o with | none => 2 | some 0 => 0 | some 1 => 1

theorem inj_fr1' : Function.Injective fr1' :=
  fun a b => (by decide : ∀ a b, fr1' a = fr1' b → a = b) a b

@[reducible] def PJ' : F → LinearOrder (Option W) :=
  fun j => if j = 0 then ofRank fr0 inj_fr0 else ofRank fr1' inj_fr1'

/-- The second reported profile: workers as before, but `f₁` finds all workers
unacceptable. -/
def P' : Profile W F := (PI, PJ')

/-- The matching computed by deferred acceptance on `P'`. -/
def μ' : Matching W F := deferredAcceptance P'

example : μ'.toFun 0 = none := by decide      -- w₀ goes unmatched (outside option)
example : μ'.toFun 1 = some 0 := by decide    -- w₁ ↦ f₀
example : μ'.invFun 0 = some 1 := by decide   -- f₀ ↦ w₁
example : μ'.invFun 1 = none := by decide     -- f₁ unmatched (prefers none)

/-- `deferredAcceptance` is a `Mechanism`: it inhabits exactly the type it was
built for. -/
example : Mechanism W F := deferredAcceptance

end MarketDesign.Example
