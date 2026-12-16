module

public import UniqueCFT.Lattice.Strip.Window.Comparison.Uniform

/-! A matrix witness records all three scalar limits before the norm
cutoff. Its reference limit is already determined by the adjoint
action on the moving vacuum. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Comparison

open Entropy Kosaki Kosaki.Fiber PulseWord.Algebra Filter ContinuousLinearMap TopologicalSpace
open scoped Topology Matrix Matrix.Norms.L2Operator RealInnerProductSpace

variable {U V B C R : ℕ → Type*}
    [∀ n, Fintype (U n)] [∀ n, Fintype (V n)]
    [∀ n, Fintype (B n)] [∀ n, Fintype (C n)] [∀ n, Fintype (R n)]
    [∀ n, DecidableEq (U n)] [∀ n, DecidableEq (V n)]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ρ : ∀ n, Matrix (U n × V n) (U n × V n) ℝ}
    {M : ∀ n, TwoCopy (ρ n) (B n) (C n) (R n)}
    {J : ∀ n, E →L[ℝ] DoubleSpace (U n) (V n) (B n) (C n)}
    {P Q : VonNeumannAlgebra H} {Ω : H} {x : E →L[ℝ] E} {v : E}

/-- A finite trial with simultaneous action and moment approximations. -/
def Witness (ρ : ∀ n, Matrix (U n × V n) (U n × V n) ℝ)
    (J : ∀ n, E →L[ℝ] DoubleSpace (U n) (V n) (B n) (C n))
    (Ω : H) (P Q : VonNeumannAlgebra H) (x : E →L[ℝ] E) : Prop :=
  ∃ (u : Trial P Q) (T : ∀ n, Matrix (U n × V n) (U n × V n) ℝ),
    MatrixApproximation (fun n => fiberRepresentation (B n × C n) (U n × V n)) J T x ∧
    Tendsto (fun n => (ρ n * T n).trace) atTop (𝓝 (inner ℂ Ω (u.joint Ω)).re) ∧
    Tendsto (fun n => domainPair (ρ n) (T n) (T n)) atTop (𝓝 (‖u.joint Ω‖ ^ 2)) ∧
    Tendsto (fun n => rangePair (Mutual.product (ρ n)) (T n) (T n))
      atTop (𝓝 (‖u.reference Ω‖ ^ 2))

theorem sequence_of_near [SeparableSpace E] (p : (E →L[ℝ] E) → Prop)
    (x : E →L[ℝ] E)
    (h : ∀ s : Finset E, ∀ ε : ℝ, 0 < ε → ∃ y, p y ∧ ‖y‖ ≤ ‖x‖ + 1 ∧
      ∀ v ∈ s, dist (x v) (y v) < ε ∧ dist (star x v) (star y v) < ε) :
    ∃ y : ℕ → E →L[ℝ] E, (∀ j, p (y j)) ∧ (∀ j, ‖y j‖ ≤ ‖x‖ + 1) ∧
      (∀ v, Tendsto (fun j => y j v) atTop (𝓝 (x v))) ∧
      ∀ v, Tendsto (fun j => adjoint (y j) v) atTop (𝓝 (adjoint x v)) := by
  let J : ℕ → E →L[ℝ] E := fun _ => ContinuousLinearMap.id ℝ E
  have hj : ∀ n, ‖J n‖ ≤ 1 := fun _ => norm_id_le
  obtain ⟨u, hu, hb, _⟩ := h ∅ 1 zero_lt_one
  have he : ∀ s : Finset E, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ y,
      p y ∧ ‖y‖ ≤ ‖x‖ + 1 ∧ ∀ v ∈ s, WordNear J n x y v ε := by
    intro s ε hε
    obtain ⟨y, hy, hk, ha⟩ := h s ε hε
    refine Eventually.of_forall fun n => ⟨y, hy, hk, ?_⟩
    intro v hv
    obtain ⟨h₁, h₂⟩ := ha v hv
    rw [dist_comm] at h₁
    rw [dist_comm, star_eq_adjoint, star_eq_adjoint] at h₂
    exact ⟨h₁, h₂⟩
  obtain ⟨y, hy, hk, h₁, h₂⟩ := StrongAction.select (x := x)
    (Z := fun _ => E →L[ℝ] E) (fun _ y => y) (fun _ => p) hj
    (K := ‖x‖ + 1) (by positivity) (fun _ => ⟨u, hu, hb⟩) he
  exact ⟨y, hy, hk, fun v => tendsto_iff_norm_sub_tendsto_zero.mpr
    (h₁.act _ v (StrongApproximation.self J v)), fun v =>
      tendsto_iff_norm_sub_tendsto_zero.mpr (h₂.act _ v (StrongApproximation.self J v))⟩

variable [∀ n, DecidableEq (B n)]

theorem words [SeparableSpace E] (hρ : ∀ n, (ρ n).trace = 1)
    (ha : ∀ δ : ℝ, 0 < δ → Nonempty (DensityApproximation M (StrongApproximation J) δ))
    (hJ : ∀ n, ‖J n‖ ≤ 1)
    (hs : ∀ u w b c, StrongApproximation J u b → StrongApproximation J w c →
      Tendsto (fun n => ⟪u n, w n⟫) atTop (𝓝 ⟪b, c⟫))
    (hv : StrongApproximation J (fun n => (M n).vacuum) v)
    (h : ∀ s : Finset E, ∀ ε : ℝ, 0 < ε → ∃ y, Witness ρ J Ω P Q y ∧ ‖y‖ ≤ ‖x‖ + 1 ∧
      ∀ a ∈ s, dist (x a) (y a) < ε ∧ dist (star x a) (star y a) < ε) :
    Nonempty (ComparisonWords M (StrongApproximation J) x v Ω P Q) := by
  obtain ⟨y, hy, hb, ht, ht'⟩ := sequence_of_near _ _ h
  unfold Witness at hy
  choose u T hu hl hd hr using hy
  have hK (j : ℕ) : ‖y j‖ < ‖x‖ + 1 + 1 := (hb j).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  choose Y hY hB hS hL hD using fun j => uniform hρ ha hJ hs (hu j) (hK j) (hl j) (hd j)
  refine ⟨⟨u, y, Y, ‖x‖ + 1 + 1, hY, hB, hS, ht, hL, hD, ?_⟩⟩
  refine ((ht' v).norm.pow 2).congr fun j => ?_
  have hv' := (hu j).strongAdjoint.act _ v hv
  apply tendsto_nhds_unique _ (hr j)
  have he := hs _ _ _ _ hv' hv'
  simp only [real_inner_self_eq_norm_sq] at he
  exact he.congr fun n => ((M n).range (T j n)).symm

end UniqueCFT.StripWindow.Comparison

end
