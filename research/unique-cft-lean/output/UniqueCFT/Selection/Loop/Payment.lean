module

public import UniqueCFT.Selection.Loop.Measurement
public import UniqueCFT.Selection.Loop.RelabelWork
public import UniqueCFT.Entropy.Repair.Payment

/-! The same measured work on the labeled square controls the two
internal readings and the exit reading. For the former the labels
are changed before the work is evaluated. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open Filter Set MeasureTheory Real Entropy Entropy.Sweep UniqueCFT.Geometry

/-- The work budget includes the work of both shoulders on the physical
angular band. The hypothesis is independent of the endpoint law. -/
def WorkCover (P : AngularProfile) (S : Finset Site → ℝ) (Z : ℕ → MotionPoint → ℝ) : Prop :=
  ∀ i : ℕ, ∀ z : MotionPoint, z.1 ∈ Icc (1/4 : ℝ) (1/3) →
    let x := exp z.2.2 * exp z.2.1.1
    let y := exp z.2.2 * exp z.2.1.2
    let b := P.scale i * z.1
    Shoulder.payment S y x b ≤ Z i z ∧ Shoulder.payment S x y b ≤ Z i z

namespace AngularProbe

variable {Ω : Type*} [MeasurableSpace Ω] {P : AngularProfile} {Q : AngularProbe P Ω}
    {S : Finset Site → ℝ} {M : ℝ} {Z : ℕ → MotionPoint → ℝ}

omit [MeasurableSpace Ω] in
theorem relabeled_radii {u : ℝ} {z : Sample Ω}
    (hz : LoopRange ((logRadii z.1).1 - u, (logRadii z.1).2 - u)) :
    exp z.1.2 * exp (Loop.innerLabels z.1.1).1 = exp u * innerRadius u z ∧
    exp z.1.2 * exp (Loop.innerLabels z.1.1).2 = exp u * capRadius u z := by
  have he := (scaled_inner u z).symm
  have ht := (scaled_outer (z := z) hz).symm
  simp only [logRadii, exp_add] at he ht
  have hd : exp z.1.2 * (exp z.1.1.1 - exp z.1.1.2) = exp u * (2 * capRadius u z) := by
    linarith only [he,ht]
  have hp := pos_of_mul_pos_right (hd.symm ▸ mul_pos (exp_pos u)
    (mul_pos two_pos (cap_pos u z))) (exp_pos z.1.2).le
  refine ⟨he,?_⟩
  simp only [Loop.innerLabels, exp_log (half_pos hp)]
  linarith only [hd]

theorem payment_bound (h : LoopData P S M) (hl : Q.localRadii) (hw : WorkCover P S Z)
    (t : ℕ → ℝ) (ij : ℕ × ℕ) :
    ∀ᵐ z ∂Q.law t ij,
      |(Q.baseline h t ij z).pos.cost| ≤ 24 * |Z ij.1 (motionProjection Q.β (relabel z))| ∧
      |(Q.baseline h t ij z).neg.cost| ≤ 24 * |Z ij.1 (motionProjection Q.β (relabel z))| ∧
      |(Q.baseline h t ij z).exit.cost| ≤ 24 * Z ij.1 (motionProjection Q.β z) := by
  have := Q.physical.radii_probability (t ij.2)
  have hx : ∀ᵐ z ∂Q.law t ij,
      LoopRange ((logRadii z.1).1 - t ij.2, (logRadii z.1).2 - t ij.2) :=
    Measure.quasiMeasurePreserving_fst.ae (hl (t ij.2))
  have hy : ∀ᵐ z ∂Q.law t ij, Q.β z.2 ∈ Icc (1/4 : ℝ) (1/3) :=
    Measure.quasiMeasurePreserving_snd.ae Q.angle.band
  filter_upwards [hx, hy, Q.cutoff_eq t ij] with z hz hb he
  have ht := Shoulder.pair_cost h.entropy h.flip (exp_pos (t ij.2)) (inner_pos (t ij.2) z)
    (cap_pos (t ij.2) z) (cap_small _ _) (cap_large _ _) (Q.cutoff_mem ij z).1
    ((Q.cutoff_mem ij z).2.trans_lt h.balance.angle)
  have hu := hw ij.1 (motionProjection Q.β (relabel z)) hb
  have hv := (hw ij.1 (motionProjection Q.β z) hb).1
  obtain ⟨hr,hc⟩ := relabeled_radii (z := z) hz
  have hi := (scaled_inner (t ij.2) z).symm
  have ho := (scaled_outer (z := z) hz).symm
  simp only [logRadii,exp_add] at hi ho
  simp only [motionProjection,relabel,hr,hc,← he] at hu
  simp only [motionProjection,hi,ho,← he] at hv
  exact ⟨ht.1.trans (mul_le_mul_of_nonneg_left (hu.1.trans (le_abs_self _)) (by norm_num)),
    ht.2.1.trans (mul_le_mul_of_nonneg_left (hu.2.trans (le_abs_self _)) (by norm_num)),
    ht.2.2.trans (mul_le_mul_of_nonneg_left hv (by norm_num))⟩

theorem measurable_cost (Q : AngularProbe P Ω) (h : LoopData P S M) (t : ℕ → ℝ)
    (ij : ℕ × ℕ) :
    Measurable (fun z => (Q.baseline h t ij z).pos.cost) ∧
    Measurable (fun z => (Q.baseline h t ij z).neg.cost) ∧
    Measurable (fun z => (Q.baseline h t ij z).exit.cost) := by
  obtain ⟨hR,hr⟩ := Q.radii t ij
  have hN : Measurable (fun _ : Sample Ω => exp (t ij.2)) := measurable_const
  have hd := (hR.add hr).measurable
  have hx := (hR.add ((Observed.const _ 2).mul hr)).measurable
  have hb := (Q.observed_cutoff t ij).measurable
  have hv := fun z => (Q.cutoff_mem ij z).1
  have hw := fun z => (Q.cutoff_mem ij z).2.trans_lt h.balance.angle
  have hp := fun z : Sample Ω => add_pos (inner_pos (t ij.2) z) (cap_pos (t ij.2) z)
  exact ⟨Shoulder.measurable_reference_cost h.entropy h.flip hN hr.measurable hR.measurable
    hb hd (fun _ => exp_pos _) (cap_pos _) hv hw (fun z => (hp z).le),
    Shoulder.measurable_reference_cost h.entropy h.flip hN hR.measurable hr.measurable
    hb hd (fun _ => exp_pos _) (inner_pos _) hv hw (fun z => (hp z).le),
    Shoulder.measurable_reference_cost h.entropy h.flip hN hR.measurable hx
    hb (hd.const_mul 2) (fun _ => exp_pos _) (inner_pos _) hv hw (fun z => (mul_pos two_pos (hp z)).le)⟩

end AngularProbe
end UniqueCFT.Selection
end
