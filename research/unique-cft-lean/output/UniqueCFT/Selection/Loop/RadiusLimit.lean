module

public import UniqueCFT.Selection.Loop.RadiusLaw
public import UniqueCFT.Selection.Loop.Isolated
public import UniqueCFT.Geometry.LoopDominated

/-! There are only two one-radius limits in the physical comparison.
Each is tested once with the centered time probability and the angular
law. The two radius labels and all bounded multipliers transfer for free. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.AngularProbe

open MeasureTheory Set Filter Real UniqueCFT.Geometry Entropy Entropy.Sweep Loop

variable {Ω : Type*} [MeasurableSpace Ω] {P : AngularProfile} {Q : AngularProbe P Ω}
    {S : Finset Site → ℝ} {M : ℝ} {t : ℕ → ℝ}

/-- Absolute convergence under the centered time and angle probabilities. -/
def RadiusLimit (Q : AngularProbe P Ω) (t : ℕ → ℝ) (E : ℝ → ℝ → ℝ) : Prop :=
  TestedNull iteratedTail (fun _ => (timeMeasure P.α).prod Q.μ) (fun ij z =>
    |E (exp (t ij.2 + z.1)) (P.scale ij.1 * Q.β z.2)|)

structure WingLimit (Q : AngularProbe P Ω) (S : Finset Site → ℝ) (t : ℕ → ℝ) : Prop where
  solo : Q.RadiusLimit t (Shoulder.soloError S)
  sweep : Q.RadiusLimit t (Shoulder.sweepError S)

theorem RadiusLimit.transfer {E : ℝ → ℝ → ℝ} (he : Q.RadiusLimit t E)
    (hm : Measurable (Function.uncurry E))
    {x : ℝ × ℝ → ℝ} (hx : Measurable x) (hb : ∀ᵐ p ∂labelLaw P.a P.b Q.χ, x p ∈ Icc P.a P.b)
    {r w : ℕ × ℕ → Sample Ω → ℝ} (hr : ∀ ij, Measurable (r ij))
    (hx' : ∀ ij, ∀ᵐ z ∂Q.law t ij, r ij z = exp (z.1.2 + x z.1.1))
    (hw : ∀ ij, Measurable (w ij)) (hd : ∀ ij z, |w ij z| ≤ 6) :
    TestedNull iteratedTail (Q.law t) (fun ij z => w ij z * E (r ij z) (Q.cutoff ij z)) := by
  have := Q.probability
  obtain ⟨C,hC,hφ⟩ := Q.physical.time.dominated P.kernel
  have hu : ∀ᵐ p ∂labelLaw P.a P.b Q.χ, |x p| ≤ |P.a| + |P.b| := by
    filter_upwards [hb] with p hp
    exact abs_le.mpr ⟨by linarith only [hp.1, neg_le_abs P.a, abs_nonneg P.b],
      by linarith only [hp.2, le_abs_self P.b, abs_nonneg P.a]⟩
  let p := fun ij : ℕ × ℕ => fun z : Sample Ω => (z.1.2 + x z.1.1 - t ij.2,z.2)
  have hp : ∀ ij, Measurable (p ij) := fun _ =>
    ((measurable_fst.snd.add (hx.comp measurable_fst.fst)).sub measurable_const).prodMk
      measurable_snd
  refine TestedNull.of_map he hp (mul_nonneg hC (exp_pos _).le)
    (fun ij => centered_map_le Q.μ Q.physical P.kernel hC hφ hx hu (t ij.2))
    (by norm_num : (0:ℝ) ≤ 6) ?_ (fun _ _ => abs_nonneg _) ?_ ?_
  · intro ij
    have hv : Measurable (fun z : ℝ × Ω => E (exp (t ij.2 + z.1)) (P.scale ij.1 * Q.β z.2)) :=
      hm.comp ((measurable_exp.comp (measurable_const.add measurable_fst)).prodMk
        (measurable_const.mul (Q.angle.sample.comp measurable_snd)))
    exact continuous_abs.measurable.comp hv
  · intro ij
    exact (hw ij).mul (hm.comp ((hr ij).prodMk (Q.observed_cutoff t ij).measurable))
  intro ij
  filter_upwards [hx' ij, Q.cutoff_eq t ij] with z hz hβ
  simp only [p, add_sub_cancel, hz, hβ, abs_mul]
  exact mul_le_mul_of_nonneg_right (hd ij z) (abs_nonneg _)

theorem WingLimit.reference (he : Q.WingLimit S t) (h : LoopData P S M)
    {x : ℝ × ℝ → ℝ} (hx : Measurable x)
    (hb : ∀ᵐ p ∂labelLaw P.a P.b Q.χ, x p ∈ Icc P.a P.b)
    {s u D : ℕ × ℕ → Sample Ω → ℝ} (hs : ∀ ij, Measurable (s ij))
    (hm : ∀ ij, Measurable (D ij)) (hp : ∀ ij z, 0 < s ij z)
    (hd : ∀ ij z, 0 ≤ D ij z) (hle : ∀ ij z, D ij z ≤ 6 * s ij z)
    (hx' : ∀ ij, ∀ᵐ z ∂Q.law t ij, exp (t ij.2) * s ij z = exp (z.1.2 + x z.1.1)) :
    Q.IsolatedLimit t (fun ij z => Shoulder.reference h.entropy h.flip (exp_pos (t ij.2))
      (hp ij z) (u ij z) (Q.cutoff_mem ij z).1 ((Q.cutoff_mem ij z).2.trans_lt h.balance.angle)
      (hd ij z)) := by
  have hr := fun ij => (hs ij).const_mul (exp (t ij.2))
  constructor
  · simp only [Shoulder.reference_wedge]
    apply he.solo.transfer (measurable_soloError h.entropy measurable_fst measurable_snd)
      hx hb hr hx' (fun ij => (hm ij).div (hs ij))
    intro ij z
    rw [Pi.div_apply, abs_of_nonneg (div_nonneg (hd ij z) (hp ij z).le), div_le_iff₀ (hp ij z)]
    exact hle ij z
  · simp only [Shoulder.reference_sweep]
    apply he.sweep.transfer (measurable_sweepError h.entropy measurable_fst measurable_snd)
      hx hb hr hx' (fun ij => (hm ij).div ((hs ij).const_mul 2))
    intro ij z
    have ht := mul_pos two_pos (hp ij z)
    rw [Pi.div_apply, abs_of_nonneg (div_nonneg (hd ij z) ht.le), div_le_iff₀ ht]
    linarith only [hle ij z, hp ij z]

theorem WingLimit.all (he : Q.WingLimit S t) (h : LoopData P S M)
    (hl : Q.localRadii) (hi : Q.innerSupport) :
    Q.IsolatedLimit t (fun ij z => (Q.baseline h t ij z).pos) ∧
    Q.IsolatedLimit t (fun ij z => (Q.baseline h t ij z).neg) ∧
    Q.IsolatedLimit t (fun ij z => (Q.baseline h t ij z).exit) := by
  let R : ℕ × ℕ → Sample Ω → ℝ := fun ij => innerRadius (t ij.2)
  let r : ℕ × ℕ → Sample Ω → ℝ := fun ij => capRadius (t ij.2)
  have hR : ∀ ij, Measurable (R ij) := fun ij => (Q.radii t ij).1.measurable
  have hr : ∀ ij, Measurable (r ij) := fun ij => (Q.radii t ij).2.measurable
  have hD : ∀ ij, Measurable (fun z => R ij z + r ij z) := fun ij => (hR ij).add (hr ij)
  have hp : ∀ ij z, 0 < R ij z := fun _ _ => inner_pos _ _
  have hq : ∀ ij z, 0 < r ij z := fun _ _ => cap_pos _ _
  have hs : ∀ ij z, r ij z ≤ 2*R ij z := fun _ _ => cap_small _ _
  have hu : ∀ ij z, R ij z ≤ 2*r ij z := fun _ _ => cap_large _ _
  have hd := fun ij z => add_pos (hp ij z) (hq ij z)
  have hx : ∀ ij, ∀ᵐ z ∂Q.law t ij, exp (t ij.2) * R ij z = exp (z.1.2 + z.1.1.2) :=
    fun _ => Eventually.of_forall fun _ => scaled_inner _ _
  have hy : ∀ ij, ∀ᵐ z ∂Q.law t ij, exp (t ij.2) * r ij z =
      exp (z.1.2 + (innerLabels z.1.1).2) := by
    intro ij
    have hh : ∀ᵐ z ∂Q.law t ij,
        LoopRange ((logRadii z.1).1 - t ij.2, (logRadii z.1).2 - t ij.2) :=
      Measure.quasiMeasurePreserving_fst.ae (hl (t ij.2))
    filter_upwards [hh] with z hz
    rw [exp_add]
    exact (relabeled_radii (z := z) hz).2.symm
  exact ⟨he.reference (u := R) h measurable_innerLabels.snd (hi.mono fun _ hz => hz.2.2)
      hr hD hq (fun ij z => (hd ij z).le)
      (fun ij z => by linarith only [hu ij z, hq ij z]) hy,
    he.reference (u := r) h measurable_snd (hi.mono fun _ hz => hz.2.1)
      hR hD hp (fun ij z => (hd ij z).le)
      (fun ij z => by linarith only [hs ij z, hp ij z]) hx,
    he.reference (u := fun ij z => R ij z + 2*r ij z) h measurable_snd
      (hi.mono fun _ hz => hz.2.1) hR (fun ij => (hD ij).const_mul 2) hp
      (fun ij z => (mul_pos two_pos (hd ij z)).le)
      (fun ij z => by linarith only [hs ij z]) hx⟩

end UniqueCFT.Selection.AngularProbe
end
