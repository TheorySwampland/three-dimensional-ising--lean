module

public import UniqueCFT.Entropy.MatrixRecordClosure
public import UniqueCFT.Entropy.MatrixGraph
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Strong-star approximation on finitely many vectors suffices for recovery
with a uniform operator norm bound in the measured subalgebra. We regularize
the graph at a small scale before taking the diagonal in the finite matrices. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open ContinuousLinearMap Filter TopologicalSpace MatrixCutoff Mutual
open scoped Topology Matrix Matrix.Norms.L2Operator

variable {H U : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℝ (H n)]
    [∀ n, CompleteSpace (H n)] [∀ n, Fintype (U n)] [∀ n, DecidableEq (U n)]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {R : ∀ n, MatrixRepresentation (U n) (H n)} {J : ∀ n, E →L[ℝ] H n}
    {A L : ℕ → Type*} [∀ n, DecidableEq (L n)] {e : ∀ n, U n ≃ A n × L n}
    {x y : E →L[ℝ] E}

namespace RecordRecoverable

private def gram (x : E →L[ℝ] E) := 1 + adjoint x * x

private def smooth (x : E →L[ℝ] E) := x * Ring.inverse (gram x)

private theorem smooth_mul (h : IsUnit (gram x)) : smooth x * gram x = x :=
  Ring.inverse_mul_cancel_right _ _ h

private theorem adjoint_mul (a b : E →L[ℝ] E) :
    adjoint (a * b) = adjoint b * adjoint a := adjoint_comp a b

private theorem smooth_adjoint (h : IsUnit (gram x)) :
    adjoint (smooth x) * gram (adjoint x) = adjoint x := by
  have he : gram (adjoint x) * x = x * gram x := by
    rw [gram, gram, adjoint_adjoint, add_mul, mul_add, one_mul, mul_one, mul_assoc]
  have hs : gram (adjoint x) * smooth x = x := by
    rw [smooth, ← mul_assoc, he, Ring.mul_inverse_cancel_right _ _ h]
  have hh := congrArg adjoint hs
  simpa only [adjoint_mul, gram, map_add, adjoint_one, adjoint_adjoint] using hh

private theorem cut_test {z : E →L[ℝ] E} {n : ℕ} (r : MatrixRepresentation (U n) (H n))
    (hz : z * gram x = x) (Y : Matrix (U n) (U n) ℝ)
    {ε : ℝ} (v : E) (a : E) (ha : gram x v = a)
    (h₁ : WordNear J n x (r.action Y) v (ε / 4))
    (h₂ : WordNear J n x (r.action Y) (x v) (ε / 4)) :
    dist (r.action (cut Y 0) (J n a)) (J n (z a)) < ε := by
  have hv : v + adjoint x (x v) = a := ha
  have he : z a = x v := by rw [← ha]; exact congrArg (fun T : E →L[ℝ] E => T v) hz
  rw [he, ← hv, map_add]
  exact (r.graph_estimate Y (J n v) (J n (x v)) (J n (adjoint x (x v)))).trans_lt
    (by linarith only [h₁.1, h₂.2])

private def DenseAt (e : ∀ n, U n ≃ A n × L n) (R : ∀ n, MatrixRepresentation (U n) (H n)) (J : ∀ n, E →L[ℝ] H n)
    (x : E →L[ℝ] E) : Prop :=
  ∀ D : Finset E, ∀ ε : ℝ, 0 < ε → ∃ y : E →L[ℝ] E, RecordRecoverable e R J y ∧
    ∀ a ∈ D, dist (y a) (x a) < ε ∧ dist (adjoint y a) (adjoint x a) < ε

private theorem DenseAt.smul_pos (h : DenseAt e R J x) {t : ℝ} (ht : 0 < t) :
    DenseAt e R J (t • x) := by
  intro D ε hε
  obtain ⟨y, hy, hd⟩ := h D (ε / t) (by positivity)
  refine ⟨_, hy.smul t, fun a ha => ?_⟩
  simp only [map_smulₛₗ, starRingEnd_apply, star_trivial, smul_apply,
    dist_smul₀, Real.norm_of_nonneg ht.le]
  exact ⟨(lt_div_iff₀' ht).mp (hd a ha).1, (lt_div_iff₀' ht).mp (hd a ha).2⟩

variable [SeparableSpace E]

private theorem smooth_recover (hJ : ∀ n, ‖J n‖ ≤ 1)
    (h : DenseAt e R J x) (hu : IsUnit (gram x)) (hv : IsUnit (gram (adjoint x))) :
    RecordRecoverable e R J (smooth x) := by
  classical
  have he (D : Finset E) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop,
      ∃ Y : Matrix (U n) (U n) ℝ, readOn (e n) Y = Y ∧ ‖Y‖ ≤ 1 ∧
        ∀ a ∈ D, WordNear J n (smooth x) ((R n).action Y) a ε := by
    let p := Ring.inverse (gram x)
    let q := Ring.inverse (gram (adjoint x))
    let T := ((D.image p ∪ D.image (x ∘ p)) ∪ D.image q) ∪ D.image (adjoint x ∘ q)
    obtain ⟨y, ⟨X, hr, hX⟩, hD⟩ := h T (ε / 4 / 2) (by positivity)
    filter_upwards [Recoverable.near hX hJ (by positivity : 0 < ε / 4) hD] with n hn
    refine ⟨cut (X n) 0, readOn_cut (e n) (hr n) 0, cut_norm _ _, fun a ha => ?_⟩
    have hp : gram x (p a) = a := congrArg (fun T : E →L[ℝ] E => T a)
      (Ring.mul_inverse_cancel _ hu)
    have hq : gram (adjoint x) (q a) = a := congrArg (fun T : E →L[ℝ] E => T a)
      (Ring.mul_inverse_cancel _ hv)
    have h₁ (b) (hb : b ∈ T) : WordNear J n (adjoint x) ((R n).action (X n)ᵀ) b (ε / 4) := by
      rw [MatrixRepresentation.transpose]
      exact ⟨(hn b hb).2, by simpa only [adjoint_adjoint] using (hn b hb).1⟩
    have hp' : p a ∈ T := Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem p ha)))
    have hxp : x (p a) ∈ T := Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem (x ∘ p) ha)))
    have hq' : q a ∈ T := Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem q ha))
    have hxq : adjoint x (q a) ∈ T := Finset.mem_union_right _
      (Finset.mem_image_of_mem (adjoint x ∘ q) ha)
    refine ⟨cut_test (R n) (smooth_mul hu) (X n) (p a) a hp (hn _ hp') (hn _ hxp), ?_⟩
    rw [← MatrixRepresentation.transpose, cut_transpose]
    exact cut_test (R n) (smooth_adjoint hu) (X n)ᵀ (q a) a hq (h₁ _ hq') (h₁ _ hxq)
  obtain ⟨Y, hy, _, hY⟩ := select e hJ zero_le_one he
  exact ⟨Y, hy, hY⟩

omit [SeparableSpace E] in
private theorem gram_limit (x : E →L[ℝ] E) :
    Tendsto (fun t : ℝ => gram (t • x)) (𝓝[>] 0) (𝓝 1) := by
  have hx : Continuous (fun t : ℝ => t • x) := continuous_id.smul continuous_const
  have hc : Continuous (fun t : ℝ => gram (t • x)) :=
    continuous_const.add ((adjoint.continuous.comp hx).mul hx)
  simpa only [gram, zero_smul, mul_zero, add_zero] using (hc.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))

private theorem dense_closure (hJ : ∀ n, ‖J n‖ ≤ 1) (h : DenseAt e R J x) :
    ∃ X, (∀ n, readOn (e n) (X n) = X n) ∧
      (∀ n, ‖X n‖ ≤ ‖x‖ + 1) ∧ MatrixApproximation R J X x := by
  apply norm_closure hJ
  intro δ hδ
  have ht := gram_limit x
  have hinv : ContinuousAt Ring.inverse (1 : E →L[ℝ] E) :=
    NormedRing.inverse_continuousAt 1
  have he : Tendsto (fun t : ℝ => x * Ring.inverse (gram (t • x))) (𝓝[>] 0) (𝓝 x) := by
    simpa only [Function.comp_apply, Ring.inverse_one, mul_one] using
      (hinv.tendsto.comp ht).const_mul x
  have hu : ∀ᶠ t : ℝ in 𝓝[>] 0, IsUnit (gram (t • x)) :=
    ht.eventually (Units.isOpen.mem_nhds isUnit_one)
  have hv : ∀ᶠ t : ℝ in 𝓝[>] 0, IsUnit (gram (adjoint (t • x))) := by
    simp only [map_smulₛₗ, starRingEnd_apply, star_trivial]
    exact (gram_limit (adjoint x)).eventually (Units.isOpen.mem_nhds isUnit_one)
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, h₁, h₂, h₃, h₄⟩ := (hp.and (hu.and (hv.and
    (Metric.tendsto_nhds.mp he δ hδ)))).exists
  refine ⟨_, ?_, h₄⟩
  have hs := (smooth_recover hJ (h.smul_pos h₁) h₂ h₃).smul t⁻¹
  rwa [smooth, smul_mul_assoc, inv_smul_smul₀ h₁.ne'] at hs

end RecordRecoverable

theorem recover_record_dense [SeparableSpace E] (e : ∀ n, U n ≃ A n × L n)
    (hJ : ∀ n, ‖J n‖ ≤ 1)
    (h : ∀ D : Finset E, ∀ ε : ℝ, 0 < ε → ∃ y : E →L[ℝ] E,
      (∃ X, (∀ n, readOn (e n) (X n) = X n) ∧ MatrixApproximation R J X y) ∧
      ∀ a ∈ D, dist (y a) (x a) < ε ∧ dist (adjoint y a) (adjoint x a) < ε) :
    ∃ X, (∀ n, readOn (e n) (X n) = X n) ∧
      (∀ n, ‖X n‖ ≤ ‖x‖ + 1) ∧ MatrixApproximation R J X x :=
  RecordRecoverable.dense_closure (e := e) (R := R) (x := x) hJ h

end UniqueCFT.Entropy.Kosaki
end
