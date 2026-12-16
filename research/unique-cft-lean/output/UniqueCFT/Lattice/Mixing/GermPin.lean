module

public import UniqueCFT.Lattice.Mixing.Projection
public import UniqueCFT.Lattice.ExternalField.PinnedLower
import Mathlib.Tactic.FieldSimp

/-!
# Conditional lower bounds across a separating record

Fix a partial observation A of a separator P. A test on the far side
can be replaced by its prediction on P. On the specified fiber, this
prediction depends only on the remaining spins of P. Thus an odds bound
against the remaining separator gives a lower product comparison against
the entire far side, even when the opposite readings are adjacent.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Contact

variable {V : Type*} (A : Finset V) (w : ↥A → Bool)

/-- Replace the coordinates of the already observed part of a record. -/
def plugPattern (σ : V → Bool) (x : V) : Bool := if hx : x ∈ A then w ⟨x, hx⟩ else σ x

lemma plugPattern_eq {σ : V → Bool} (h : σ ∈ patternEvent A w) : plugPattern A w σ = σ := by
  have he : (fun i : ↥A => σ i.val) = w := h
  funext i
  by_cases hi : i ∈ A
  · exact (dite_eq_left hi).trans (congrFun he ⟨i, hi⟩).symm
  · exact dite_eq_right hi

lemma SpinLocal.plug [DecidableEq V] {P : Finset V} {F : (V → Bool) → ℝ} (h : SpinLocal P F) :
    SpinLocal (P \ A) (fun σ => F (plugPattern A w σ)) := by
  intro σ τ he
  apply h
  intro x hx
  by_cases ha : x ∈ A
  · simp [plugPattern, ha]
  · simp only [plugPattern, dite_eq_right ha, he x (Finset.mem_sdiff.mpr ⟨hx, ha⟩)]

variable [Fintype V] (J : V → V → ℝ)

lemma pinnedAverage_eq_average (F : (V → Bool) → ℝ) :
    pinnedAverage J 0 A w F =
      DSS.average J 0 (fun σ => F σ * patternTest A w σ) /
      DSS.average J 0 (patternTest A w) := by
  rw [DSS.average, DSS.average, div_div_div_cancel_right₀ (DSS.part_pos _ _).ne']
  unfold pinnedAverage pinnedPart pinnedMass
  have htest : ∀ σ, patternTest A w σ =
      if σ ∈ patternEvent A w then (1 : ℝ) else 0 := by
    intro σ
    unfold patternTest
    exact if_congr Iff.rfl rfl rfl
  simp only [htest, ite_mul, mul_ite, mul_one, zero_mul, mul_zero]

lemma pinnedAverage_congr {F G : (V → Bool) → ℝ}
    (h : ∀ σ ∈ patternEvent A w, F σ = G σ) :
    pinnedAverage J 0 A w F = pinnedAverage J 0 A w G := by
  unfold pinnedAverage pinnedMass
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hs : σ ∈ patternEvent A w
  · rw [h σ hs]
  · simp [hs]

lemma project_nonneg (P : Finset V) {G : (V → Bool) → ℝ} (hg : ∀ σ, 0 ≤ G σ)
    (σ : V → Bool) : 0 ≤ project J P G σ := by
  refine div_nonneg (Finset.sum_nonneg fun τ _ => ?_) (observed_pos _ _ _).le
  split
  · exact mul_nonneg (DSS.mass_pos _ _ _).le (hg τ)
  · exact le_rfl

variable {P D S : Finset V} {F G : (V → Bool) → ℝ}

lemma pinned_project_mul (hAP : A ⊆ P) (hPD : P ⊆ D)
    (hcut : ∀ x ∈ D, x ∉ P → ∀ y, y ∉ D → J x y = 0 ∧ J y x = 0)
    (hf : ∀ σ τ, (∀ v, v ∉ D ∨ v ∈ P → σ v = τ v) → F σ = F τ)
    (hg : SpinLocal D G) :
    pinnedAverage J 0 A w (fun σ => F σ * project J P G σ) =
      pinnedAverage J 0 A w (fun σ => F σ * G σ) := by
  have hm := average_project_mul J D P G (fun σ => F σ * patternTest A w σ) hPD hcut hg
    (fun σ τ he => congrArg₂ (· * ·) (hf σ τ he)
      (patternTest_local A w σ τ (fun v hv => he v (Or.inr (hAP hv)))))
  rw [pinnedAverage_eq_average, pinnedAverage_eq_average]
  simp_rw [mul_comm (F _) (project J P G _), mul_comm (F _) (G _), mul_assoc]
  rw [hm]

/-- Lower bound in each fiber, with no lower bound on its probability. -/
theorem pinned_product_across [DecidableEq V] (hAP : A ⊆ P) (hPD : P ⊆ D)
    (hcut : ∀ x ∈ D, x ∉ P → ∀ y, y ∉ D → J x y = 0 ∧ J y x = 0)
    (hS : ∀ x ∈ S, x ∉ D ∨ x ∈ P)
    (lf : SpinLocal S F) (lg : SpinLocal D G) (hf : ∀ σ, 0 ≤ F σ) (hg : ∀ σ, 0 ≤ G σ)
    {C : ℝ} (h : ∀ f, CrossRatioBound (blockWeight J f S (P \ A)) C) :
    pinnedAverage J 0 A w F * pinnedAverage J 0 A w G ≤
      C * pinnedAverage J 0 A w (fun σ => F σ * G σ) := by
  let L := fun σ => project J P G (plugPattern A w σ)
  have hl : SpinLocal (P \ A) L := (project_local J P G).plug A w
  have he (σ : V → Bool) (hσ : σ ∈ patternEvent A w) : L σ = project J P G σ :=
    congrArg (project J P G) (plugPattern_eq A w hσ)
  have hp := pinnedAverage_product_lower J 0 S (P \ A) A w lf hl hf
    (fun _ => project_nonneg J P hg _) h
  have hg' : pinnedAverage J 0 A w (project J P G) = pinnedAverage J 0 A w G := by
    simpa only [one_mul] using pinned_project_mul A w J hAP hPD hcut
      (F := fun _ => 1) (fun _ _ _ => rfl) lg
  have hf' : ∀ σ τ, (∀ v, v ∉ D ∨ v ∈ P → σ v = τ v) → F σ = F τ :=
    fun σ τ e => lf σ τ fun v hv => e v (hS v hv)
  have hfg := pinnedAverage_congr A w J (F := fun σ => F σ * L σ)
    (G := fun σ => F σ * project J P G σ) (fun σ hσ => congrArg (F σ * ·) (he σ hσ))
  rw [pinnedAverage_congr A w J he, hg', hfg, pinned_project_mul A w J hAP hPD hcut hf' lg] at hp
  exact hp

theorem spinProb_across [DecidableEq V] (hAP : A ⊆ P) (hPD : P ⊆ D)
    (hcut : ∀ x ∈ D, x ∉ P → ∀ y, y ∉ D → J x y = 0 ∧ J y x = 0)
    (hS : ∀ x ∈ S, x ∉ D ∨ x ∈ P)
    {U W : Set (V → Bool)} (lu : EventLocal S U) (lw : EventLocal D W)
    {C : ℝ} (h : ∀ f, CrossRatioBound (blockWeight J f S (P \ A)) C) :
    spinProb J 0 (U ∩ patternEvent A w) * spinProb J 0 (W ∩ patternEvent A w) ≤
      C * spinProb J 0 ((U ∩ W) ∩ patternEvent A w) * spinProb J 0 (patternEvent A w) := by
  have hp : pinnedProb J 0 A w U * pinnedProb J 0 A w W ≤ C * pinnedProb J 0 A w (U ∩ W) := by
    simp only [pinnedProb_eq_pinnedAverage]
    refine (pinned_product_across A w J hAP hPD hcut hS lu.indicator lw.indicator
      (fun _ => by split <;> norm_num) (fun _ => by split <;> norm_num) h).trans_eq ?_
    apply congrArg (C * ·)
    apply congrArg (pinnedAverage _ _ _ _)
    funext σ
    by_cases hu : σ ∈ U <;> by_cases hw : σ ∈ W <;> simp [hu, hw]
  simp only [pinnedProb_eq_div] at hp
  have hz := spinProb_pattern_pos J 0 A w
  field_simp at hp
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hp

end UniqueCFT.Mixing

end
