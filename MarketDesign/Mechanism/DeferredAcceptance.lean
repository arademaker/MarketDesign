import MarketDesign.Mechanism.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Gale–Shapley Deferred Acceptance (worker-proposing)

The one-to-one, worker-proposing deferred acceptance algorithm of Gale & Shapley
(1962), following Agarwal & Budish, *Market Design*, §2.3.1.

We work over finite sides `I` (workers) and `J` (firms). The algorithm is encoded
via **rejection sets** `R : I → Finset J`: `j ∈ R i` means firm `j` has (so far)
rejected worker `i`. Given `R`, everything is recomputable:

* `workerProposal P R i` — the firm `i` proposes to this round: the most preferred
  acceptable firm (under `i`'s reported order `P.1 i`) that has *not* rejected `i`.
  Taken as the `max'` over `{none} ∪ {some j | j ∉ R i}`, so `none` (unmatched) is
  always a candidate and the max is well defined.
* `firmHold P prop j` — the worker firm `j` tentatively holds given the round's
  proposals `prop`: the most preferred acceptable applicant (under `P.2 j`), again
  as a `max'` over `{none} ∪ {some i | prop i = some j}`.
* `step P R` — one round: a worker whose proposal is rejected by the firm it
  points at gets that firm added to its rejection set. By construction
  `R i ⊆ step P R i`, so rejection sets only grow.

Per the design note (advisor), we do **not** use well-founded recursion. Instead
we iterate `step` a fixed `Fintype.card I * Fintype.card J` times. That bound is
enough to reach a fixed point (each non-trivial round strictly grows the total
rejection count, which is bounded by `card I * card J`), it makes the mechanism
computable, and it turns termination into a *lemma* rather than a definitional
obligation.

The only proof obligation discharged here is the `Matching.coherent` field.
Stability and strategy-proofness are separate results for a later phase.
-/

namespace MarketDesign

open scoped BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The set of partners worker `i` may still propose to, as elements of
`Option J`: the outside option `none`, plus every firm not yet in `R i`. -/
def workerCands (R : I → Finset J) (i : I) : Finset (Option J) :=
  insert none ((Finset.univ.filter (fun j => j ∉ R i)).image some)

/-- The firm worker `i` proposes to given rejection sets `R`: `i`'s most preferred
option among `none` and the firms that have not rejected `i`. -/
def workerProposal (P : Profile I J) (R : I → Finset J) (i : I) : Option J :=
  letI := P.1 i
  (workerCands R i).max' ⟨none, Finset.mem_insert_self _ _⟩

/-- The applicants to firm `j` under proposal vector `prop`, as elements of
`Option I`: the outside option `none`, plus every worker proposing to `j`. -/
def firmCands (prop : I → Option J) (j : J) : Finset (Option I) :=
  insert none ((Finset.univ.filter (fun i => prop i = some j)).image some)

/-- The worker firm `j` tentatively holds under proposal vector `prop`: `j`'s most
preferred option among `none` and the workers currently proposing to it. -/
def firmHold (P : Profile I J) (prop : I → Option J) (j : J) : Option I :=
  letI := P.2 j
  (firmCands prop j).max' ⟨none, Finset.mem_insert_self _ _⟩

/-- One round of deferred acceptance. Each worker `i` proposes to `workerProposal`;
if the firm it points at holds someone else, that firm is added to `i`'s rejection
set. Written as an explicit union with `R i`, so `R i ⊆ step P R i` definitionally. -/
def step (P : Profile I J) (R : I → Finset J) : I → Finset J :=
  fun i =>
    match workerProposal P R i with
    | none => R i
    | some j =>
        if firmHold P (fun i' => workerProposal P R i') j = some i then R i
        else insert j (R i)

/-- The number of rounds it suffices to iterate `step`: one per potential
(worker, firm) pair. Each non-trivial round adds at least one rejection, and the
total rejection count is bounded by this, so a fixed point is reached within
`daBound` rounds (see `da_fixpoint`). -/
def daBound (I J : Type*) [Fintype I] [Fintype J] : ℕ :=
  Fintype.card I * Fintype.card J

/-- The rejection sets after running deferred acceptance to its fixed-point bound.
-/
def daRejections (P : Profile I J) : I → Finset J :=
  (step P)^[daBound I J] (fun _ => ∅)

/-- Worker `i`'s final partner under deferred acceptance. -/
def daToFun (P : Profile I J) (i : I) : Option J :=
  workerProposal P (daRejections P) i

/-- Firm `j`'s final partner under deferred acceptance. -/
def daInvFun (P : Profile I J) (j : J) : Option I :=
  firmHold P (fun i => workerProposal P (daRejections P) i) j

/-!
## Coherence

We now discharge the `Matching.coherent` obligation: `daToFun i = some j ↔
daInvFun j = some i`. The `←` direction is pure `Finset` membership; the `→`
direction is where deferred acceptance's fixed-point property is used.
-/

/-- Rejection sets only grow: `R i ⊆ step P R i`, by construction of `step`. -/
theorem subset_step (P : Profile I J) (R : I → Finset J) (i : I) :
    R i ⊆ step P R i := by
  intro x hx
  simp only [step]
  split
  · exact hx
  · split_ifs with hc
    · exact hx
    · exact Finset.mem_insert_of_mem hx

omit [Fintype I] [DecidableEq I] in
/-- If worker `i`'s proposal under `R` is firm `j`, then `j` has not rejected `i`
yet (`j ∉ R i`): the proposal is chosen among firms outside `R i`. -/
theorem workerProposal_not_rejected (P : Profile I J) (R : I → Finset J) (i : I)
    (j : J) (h : workerProposal P R i = some j) : j ∉ R i := by
  have hmem : workerProposal P R i ∈ workerCands R i := by
    letI := P.1 i; exact Finset.max'_mem _ _
  rw [h] at hmem
  simpa [workerCands] using hmem

/-- Iterating a fixed point of `step` leaves it unchanged. -/
theorem step_iterate_fixed (P : Profile I J) (R : I → Finset J)
    (h : step P R = R) : ∀ k, (step P)^[k] R = R := by
  intro k
  induction k with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, h]

omit [DecidableEq I] [DecidableEq J] in
/-- The total number of rejections is at most `daBound I J`. -/
theorem daTotal_le (R : I → Finset J) :
    (∑ i, (R i).card) ≤ daBound I J := by
  rw [daBound]
  calc ∑ i, (R i).card
      ≤ ∑ _i : I, Fintype.card J := by
        apply Finset.sum_le_sum
        intro i _
        rw [← Finset.card_univ]
        exact Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card I * Fintype.card J := by
        rw [Finset.sum_const, Finset.card_univ]; simp

/-- A non-trivial round strictly increases the total rejection count. -/
theorem daTotal_lt_of_ne (P : Profile I J) (R : I → Finset J)
    (hne : step P R ≠ R) :
    (∑ i, (R i).card) < ∑ i, ((step P R) i).card := by
  apply Finset.sum_lt_sum
  · intro i _
    exact Finset.card_le_card (subset_step P R i)
  · by_contra hcon
    simp only [not_exists, not_and, not_lt] at hcon
    apply hne
    funext i
    exact (Finset.eq_of_subset_of_card_le (subset_step P R i)
      (hcon i (Finset.mem_univ i))).symm

/-- **Fixed point reached.** After `daBound I J` rounds, `step` is the identity:
no further rejections occur. This is the termination content of the algorithm,
recast as a lemma (rather than a well-founded-recursion obligation). -/
theorem da_fixpoint (P : Profile I J) :
    step P (daRejections P) = daRejections P := by
  by_contra hcon
  -- No prefix of the iteration is a fixed point (else it would propagate to `daBound`).
  have hno : ∀ k, k ≤ daBound I J →
      step P ((step P)^[k] (fun _ => ∅)) ≠ (step P)^[k] (fun _ => ∅) := by
    intro k hk hfix
    apply hcon
    have hsplit : daRejections P = (step P)^[k] (fun _ => ∅) := by
      rw [daRejections, ← Nat.sub_add_cancel hk, Function.iterate_add_apply]
      exact step_iterate_fixed P _ hfix (daBound I J - k)
    rw [hsplit]; exact hfix
  -- Hence the total strictly grows every round, forcing `k ≤ total after k rounds`.
  have key : ∀ k, k ≤ daBound I J + 1 →
      k ≤ ∑ i, ((step P)^[k] (fun _ => ∅) i).card := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro hk
      have hstrict :
          (∑ i, ((step P)^[n] (fun _ => ∅) i).card)
            < ∑ i, ((step P)^[n + 1] (fun _ => ∅) i).card := by
        rw [Function.iterate_succ_apply']
        exact daTotal_lt_of_ne P _ (hno n (by omega))
      have ihn := ih (by omega)
      omega
  have hge : daBound I J + 1
      ≤ ∑ i, ((step P)^[daBound I J + 1] (fun _ => ∅) i).card :=
    key (daBound I J + 1) (le_refl _)
  have hle : (∑ i, ((step P)^[daBound I J + 1] (fun _ => ∅) i).card) ≤ daBound I J :=
    daTotal_le _
  omega

/-- **Coherence of deferred acceptance.** Worker `i` is matched to firm `j` iff
firm `j` is matched to worker `i`. The `←` direction is membership in
`firmCands`; the `→` direction uses `da_fixpoint`. -/
theorem da_coherent (P : Profile I J) (i : I) (j : J) :
    daToFun P i = some j ↔ daInvFun P j = some i := by
  constructor
  · intro hj
    have hstep : step P (daRejections P) i = daRejections P i := by
      rw [da_fixpoint]
    simp only [daToFun] at hj
    simp only [step, hj] at hstep
    by_cases hc :
        firmHold P (fun i' => workerProposal P (daRejections P) i') j = some i
    · rw [daInvFun]; exact hc
    · exfalso
      rw [if_neg hc] at hstep
      have hnotin : j ∉ daRejections P i :=
        workerProposal_not_rejected P _ i j hj
      have : j ∈ daRejections P i :=
        hstep ▸ Finset.mem_insert_self j (daRejections P i)
      exact hnotin this
  · intro hi
    rw [daInvFun] at hi
    have hmem : (some i) ∈ firmCands (fun i => workerProposal P (daRejections P) i) j := by
      letI := P.2 j; rw [← hi]; exact Finset.max'_mem _ _
    rw [daToFun]
    simpa [firmCands] using hmem

/-- The **Gale–Shapley worker-proposing deferred acceptance mechanism** as a
`Mechanism I J`: it maps each reported profile to the matching it computes. -/
def deferredAcceptance (P : Profile I J) : Matching I J where
  toFun := daToFun P
  invFun := daInvFun P
  coherent := da_coherent P

end MarketDesign
