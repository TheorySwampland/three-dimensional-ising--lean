module

public import IsingI.Correction.Buffer
import IsingI.Correction.Cover
import IsingI.Geometry
import IsingI.WireBound.Geometry

/-! A buffer is covered by a bounded number of boxes of the original
radius. For each box, enlarge the ordinary domain before applying the
single-leg bound. The comparison of distant spin correlations is uniform in
the locations of the covering centers. -/

@[expose] public section
noncomputable section
namespace IsingI.BoxHit

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Grid RandomCurrent
open IsingI.Correction IsingI.WireBound

section Finite

variable {V E ι : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Union bound over a deterministic cover, with the ordinary two-current
law kept fixed throughout the sum. -/
theorem ordinaryHit_le_sum (g : RandomCurrent.Graph V E) (D : Finset V) (w : V)
    (B : Finset V) (O : Finset ι) (W : ι → Finset V)
    (hc : ∀ z ∈ B, ∃ o ∈ O, z ∈ W o) :
    ordinaryHit g D w B ≤ ∑ o ∈ O, ordinaryHit g D w (W o) := by
  have hpoint (u v : State E) :
      (if ¬ Disjoint (g.root w u v) B then (1 : ℝ) else 0) ≤
        ∑ o ∈ O, if ¬ Disjoint (g.root w u v) (W o) then 1 else 0 := by
    split
    · rename_i h
      obtain ⟨z, hz, hzB⟩ := Finset.not_disjoint_iff.mp h
      obtain ⟨o, ho, hzo⟩ := hc z hzB
      have hh : ¬Disjoint (g.root w u v) (W o) :=
        Finset.not_disjoint_iff.mpr ⟨z, hz, hzo⟩
      exact le_trans (le_of_eq (ite_eq_left (α := ℝ) (t := 1) (e := 0) hh).symm)
        (Finset.single_le_sum (f := fun j =>
          if ¬ Disjoint (g.root w u v) (W j) then (1 : ℝ) else 0)
          (fun _ _ => by split <;> norm_num) ho)
    · exact Finset.sum_nonneg fun _ _ => by split <;> norm_num
  unfold ordinaryHit
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  unfold RandomCurrent.Graph.two
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun u _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hpoint u v)
    (mul_nonneg (g.mass_nonneg _ _ _) (g.mass_nonneg _ _ _))

end Finite

private theorem exists_displaced_comparison (ν : CriticalState) :
    ∃ K : ℝ, 0 < K ∧ ∀ w x o : Site, 0 < latticeRadius (w - o) →
      latticeRadius (w - x) ≤ 2 * latticeRadius (w - o) →
      spinCorrelation ν (w - o) ≤ K * spinCorrelation ν (w - x) := by
  obtain ⟨c, hc, hcomp⟩ := correlation_comparison ν 2 (by decide)
  refine ⟨27 / c, by positivity, fun w x o hpos hnear => ?_⟩
  have h₁ := (hcomp _ hpos (w-o)).2 le_rfl
  have h₂ := (hcomp _ hpos (w-x)).1 (mem_box_iff_latticeRadius_le.mpr hnear)
  refine h₁.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith only [h₂]

private theorem far_center {b k L r : ℕ} {o x w : Site} (hb : 1 ≤ b) (hr : 0 < r)
    (hL : 2*b + k ≤ L) (ho : o ∈ translate x (box (b*r)))
    (hw : L*r ≤ latticeRadius (w - x)) :
    k*r ≤ latticeRadius (w-o) ∧ 0 < latticeRadius (w-o) ∧
      latticeRadius (w-x) ≤ 2 * latticeRadius (w-o) := by
  have ht := radius_triangle w o x
  have hdist := mem_cube.mp ho
  have hlo := (Nat.mul_le_mul_right r hL).trans hw
  rw [Nat.add_mul, Nat.mul_assoc] at hlo
  have hbr := Nat.mul_pos hb hr
  omega

private theorem ordinaryHit_le_small_box {ν : CriticalState}
    {m : ℝ → Magnetization} (h : OrdinaryComparison m)
    {n k r : ℕ} {C : ℝ} (hC : 0 < C)
    (hleg : ∀ t : ℝ, 0 ≤ t → SingleLeg ν (m t) r k C)
    (D : Finset ↥(box n)) (w : ↥(box n)) (hw : w ∈ D) (o : Site)
    (hfar : k*r ≤ latticeRadius (w.val-o)) :
    ordinaryHit (graph (box n)) D w (window n o r) ≤
      (C / Real.sqrt (density ν r) * spinCorrelation ν (w.val-o))^2 := by
  let T := box n ∪ translate o (box ((k+1)*r))
  have hT : box n ⊆ T := Finset.subset_union_left
  have hsmall : translate o (box r) ⊆ T :=
    (cube_mono o (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))).trans Finset.subset_union_right
  have hbuf : translate o (box (k*r)) ⊆ T :=
    (cube_mono o (Nat.mul_le_mul_right r (Nat.le_succ k))).trans Finset.subset_union_right
  have hc := div_nonneg hC.le (Real.sqrt_nonneg (density ν r))
  apply h n D w hw o r T hT hsmall _ (mul_nonneg hc (ν.spinCorrelation_nonneg _))
  intro t ht
  exact (hleg t ht T o hbuf w.val (hT w.property) hfar).trans
    (mul_le_mul_of_nonneg_left (G_le_spinCorrelation ν T o w.val) hc)

/-- One constant works simultaneously for all radii with the same
single-leg estimate. In particular it is independent of the mark location,
ambient volume and terminal scale. -/
theorem exists_bufferHit (ν : CriticalState) {m : ℝ → Magnetization}
    (h : OrdinaryComparison m) (b k : ℕ) (hb : 1 ≤ b) {C : ℝ} (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ r L : ℕ, 0 < r → 2*b+k ≤ L →
      (∀ t : ℝ, 0 ≤ t → SingleLeg ν (m t) r k C) → BufferHit ν r b L K := by
  obtain ⟨J, hJ, hcompare⟩ := exists_displaced_comparison ν
  refine ⟨125 * (b : ℝ)^3 * (C * J)^2, by positivity, ?_⟩
  intro r L hr hL hleg n i x _ _ _ w hw hfar
  obtain ⟨O, hO⟩ := exists_cover x hr (Nat.le_mul_of_pos_left r hb)
  have hcard : (O.card : ℝ) ≤ 125 * (b : ℝ)^3 := by
    apply le_of_mul_le_mul_right _ (show 0 < (r : ℝ)^3 by positivity)
    exact hO.2.2.trans_eq (by rw [Nat.cast_mul, mul_pow, mul_assoc])
  let D := (foldedBox n i).side
  let W (o : Site) := window n o r
  have hcover : ∀ z ∈ window n x (b*r), ∃ o ∈ O, z ∈ W o := by
    intro z hz
    obtain ⟨o, ho, hzo⟩ := hO.2.1 z.val (mem_inside.mp hz)
    exact ⟨o, ho, mem_inside.mpr (mem_translate.mpr hzo)⟩
  let cost := spinCorrelation ν (w.val - x) ^ 2 / density ν r
  have hq := density_pos ν hr
  have hcost : 0 ≤ cost := div_nonneg (sq_nonneg _) hq.le
  have hsmall (o : Site) (ho : o ∈ O) :
      ordinaryHit (graph (box n)) D w (W o) ≤ (C * J)^2 * cost := by
    obtain ⟨hsep, hpos, hnear⟩ := far_center hb hr hL (hO.1 ho) hfar
    refine (ordinaryHit_le_small_box h hC hleg D w hw o hsep).trans ?_
    have hc := div_nonneg hC.le (Real.sqrt_nonneg (density ν r))
    have hcomp := hcompare w.val x o hpos hnear
    refine (pow_le_pow_left₀ (mul_nonneg hc (ν.spinCorrelation_nonneg _))
      (mul_le_mul_of_nonneg_left hcomp hc) 2).trans_eq ?_
    rw [mul_pow, div_pow, Real.sq_sqrt hq.le]
    unfold cost
    ring
  refine (ordinaryHit_le_sum _ D w _ O W hcover).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ hsmall).trans ?_
  rw [nsmul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcard (sq_nonneg _)) hcost

end IsingI.BoxHit
end
