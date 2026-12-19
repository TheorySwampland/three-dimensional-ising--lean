module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Deformation.Definition
public import StressTensor.IsingIII.Deformation.Profile
import StressTensor.IsingIII.Deformation.Gram
import StressTensor.IsingIII.Deformation.Statistic
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At a fixed number of distinct centers the same scale controls both
covariance matrices. Their sums grow at most linearly, while the square
of the signed mean gap grows quadratically. -/

@[expose] public section
namespace StressTensor.IsingIII.Deformation

open Filter MeasureTheory
open QFTInfra.Foundation (Point)
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open Shear.Fusion (transport)
open scoped Topology
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Deformation (Test)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {F : Change} {p : Point 2} {U : Set (Point 2)}

private theorem count {M L b : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L) (hb : 0 < b) :
    ∃ m : ℕ, 0 < m ∧ M * (m * L + m * L) < ((m : ℝ) * b) ^ 2 := by
  obtain ⟨m,hm⟩ := exists_nat_gt (M * (L + L) / b ^ 2)
  have hp : 0 < (m : ℝ) := lt_of_le_of_lt (by positivity) hm
  refine ⟨m,Nat.cast_pos.mp hp,?_⟩
  calc
    _ = (m : ℝ) * (M * (L + L)) := by ring
    _ < (m : ℝ) * (m * b ^ 2) :=
      mul_lt_mul_of_pos_left ((div_lt_iff₀ (sq_pos_of_pos hb)).mp hm) hp
    _ = _ := by ring

private theorem distinct_centers (p : Point 2) {r : ℝ} (hr : 0 < r) (m : ℕ) :
    ∃ x : Fin m → Point 2, Function.Injective x ∧ ∀ i, dist (x i) p < r := by
  let t := Set.Infinite.natEmbedding _ (Set.Ioo_infinite hr)
  refine ⟨fun i => (fun _ => (t i.val).val) + p, ?_, ?_⟩
  · intro i j hij
    exact Fin.ext (t.injective (Subtype.ext (congrFun (add_right_cancel hij) 0)))
  intro i
  obtain ⟨hi,hi'⟩ := (t i.val).property
  rw [dist_add_self_left, pi_norm_const, Real.norm_of_nonneg hi.le]
  exact hi'

private theorem local_test {r s : ℝ} {q : Point 2} (hr : Metric.ball p r ⊆ U)
    (hq : dist q p < r / 2) (hs : 0 < s) (hs' : s < r / 2)
    {f : RealTest} (hf : Score.Window f) (hb : ∀ z ∈ tsupport ⇑f, ‖z‖ ≤ 1) :
    HasCompactSupport ⇑(transport q hs f) ∧ tsupport ⇑(transport q hs f) ⊆ U := by
  refine ⟨Score.transport_compact q hs hf.compact, ?_⟩
  intro y hy
  exact hr (Metric.mem_ball.mpr ((dist_triangle y q p).trans_lt
    ((add_lt_add ((transport_near hs hb hy).trans_lt hs') hq).trans_eq (add_halves _))))

/-- Any choice of tests realizing the pullback identity has the same
singularity property on the original local observation space. -/
theorem Profile.singular (P : Profile F μ Δ p) (h : IsMagneticCFTLimit ν z μ R Δ)
    (hU : U ∈ 𝓝 p) (pull : Test U → RealTest) (hpull : ∀ t, F.Pulls t.val (pull t)) :
    (μ.toMeasure.map (fun (ψ : TemperedField) (t : Test U) => ψ t.val)).MutuallySingular
      (μ.toMeasure.map (fun (ψ : TemperedField) (t : Test U) => ψ (pull t))) := by
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨W,B,hW,hB,henv⟩ := F.envelope p P.left_bound P.right_bound
  obtain ⟨L,hL,hgram⟩ := gram_envelope h hW B hB
  refine singular_of_array h (fun t : Test U => t.val) pull ?_
  intro M hM
  obtain ⟨m,hm,hm'⟩ := count hM hL P.gap_pos
  have ht := lt_min P.radius_pos (half_pos hr)
  obtain ⟨x,hx,hnear⟩ := distinct_centers p ht m
  have hq (i : Fin m) := (lt_min_iff.mp (hnear i)).1
  have hq' (i : Fin m) := (lt_min_iff.mp (hnear i)).2
  obtain ⟨s,hxg,hyg,hst⟩ := ((hgram m hm x hx).and
    ((hgram m hm (F.φ ∘ x) (F.φ.injective.comp hx)).and
      (eventually_le_atBot (⟨_,half_pos ht⟩ : Set.Ioi (0 : ℝ))))).exists
  have hs : s.val < min P.r (r / 2) := lt_of_le_of_lt hst (half_lt_self ht)
  obtain ⟨hs₁,hs₂⟩ := lt_min_iff.mp hs
  let u : Fin m → Test U := fun i =>
    ⟨_,local_test hball (hq' i) s.property hs₂ P.left P.left_bound⟩
  let w : Fin m → Test U := fun i =>
    ⟨_,local_test hball (hq' i) s.property hs₂ P.right P.right_bound⟩
  have hu (i : Fin m) := P.left.positive (x i) s.property
  have hw (i : Fin m) := P.right.positive (x i) s.property
  have h₁ (i : Fin m) := henv P.f (Or.inl rfl) (x i) ((hq i).trans_le P.small)
    s.val s.property (hs₁.trans_le P.small)
  have h₂ (i : Fin m) := henv P.g (Or.inr rfl) (x i) ((hq i).trans_le P.small)
    s.val s.property (hs₁.trans_le P.small)
  have hX := hxg (fun i => (u i).val) (fun i => (w i).val)
    (fun i => ⟨(hu i).1,(hw i).1⟩)
    (fun i y => ⟨(hu i).2 y,(h₁ i).1 y⟩) (fun i y => ⟨(hw i).2 y,(h₂ i).1 y⟩)
  have hY := hyg (fun i => pull (u i)) (fun i => pull (w i))
    (fun i => ⟨(hpull _).ne_zero (hu i).1,(hpull _).ne_zero (hw i).1⟩)
    (fun i y => ⟨(hpull _).nonneg (hu i).2 y,(h₁ i).2 _ (hpull _) y⟩)
    (fun i y => ⟨(hpull _).nonneg (hw i).2 y,(h₂ i).2 _ (hpull _) y⟩)
  let α := s.val ^ (2 * Δ) * P.d
  have ha : α ^ 2 = (s.val ^ (2 * Δ)) ^ 2 := by
    unfold α
    rcases P.sign with hd | hd <;> rw [hd] <;> ring
  have hdiff (i : Fin m) :
      P.b ≤ α * (mixedMoment μ ![pull (u i),pull (w i)] - mixedMoment μ ![(u i).val,(w i).val]) :=
    P.gap (x i) (hq i) _ s.property hs₁ _ _ (hpull _) (hpull _)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hdiff i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  refine ⟨m,u,w,α,?_⟩
  simp only [ha]
  exact (mul_le_mul_of_nonneg_left (add_le_add hX hY) hM).trans_lt
    (hm'.trans_le (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) P.gap_pos.le) hsum 2))

end StressTensor.IsingIII.Deformation
