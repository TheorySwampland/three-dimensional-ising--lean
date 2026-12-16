module

public import UniqueCFT.Selection.Loop.Band
public import UniqueCFT.Selection.Loop.Marginal
public import UniqueCFT.Selection.PotentialShift
public import UniqueCFT.Entropy.Loop.Sample

/-! The physical table at one angle. Boundedness of the radius
marginal and the separated mutual informations is proved from the
label law and the disk exterior estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open Geometry MeasureTheory Filter Set Real Entropy Entropy.Sweep

variable {P : AngularProfile} {χ : ℝ × ℝ → ℝ} {B β : ℝ}
    {q : ℝ → (ℝ × ℝ) → SingleWing ℂ} {S : Finset Site → ℝ}
    {I : ℝ → ℝ → ℝ → ℝ} {a b c E L C d : ℝ}

/-- The window used to pay for the anchor may be larger than the
physical radius interval. -/
structure RadiusWindow (P : AngularProfile) (a c E L : ℝ) : Prop where
  positive : 0 < a
  left : a ≤ exp P.a
  right : exp P.b ≤ c
  cost : 0 ≤ E
  length : 0 ≤ L

theorem RadiusWindow.fixed (hw : RadiusWindow P a c E L) (hc : LabelTest χ P.a P.b B) :
    FixedCost a c E (marginal P.a P.b B) L :=
  ⟨hw.positive, hw.left.trans ((exp_le_exp.mpr hc.width.le).trans hw.right),
    hw.cost, marginal_nonneg hc, hw.length⟩

theorem RadiusWindow.density (hw : RadiusWindow P a c E L) (hc : LabelTest χ P.a P.b B) :
    Measure.map (fun z => exp z.2) (labelLaw P.a P.b χ) ≤
      ENNReal.ofReal (marginal P.a P.b B) • volume.restrict (Ioc a c) := by
  apply (radius_marginal hc).trans
  apply Measure.le_iff.mpr
  intro s hs
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_right (Measure.le_iff.mp
    (Measure.restrict_mono (Ioc_subset_Ioc hw.left hw.right) le_rfl) s hs) _

/-- In addition to the geometric identifications, the input is the
graph change at the actual upper joint in a single time half-line. -/
structure Table (P : AngularProfile) (χ : ℝ × ℝ → ℝ)
    (q : ℝ → (ℝ × ℝ) → SingleWing ℂ) (S : Finset Site → ℝ)
    (I : ℝ → ℝ → ℝ → ℝ) (β a c E L : ℝ) : Prop where
  sample : ∀ t, ∀ᵐ z ∂labelLaw P.a P.b χ, (q t z).Placed S I β t z
  finite : ∀ t, 0 ≤ t → SingleWing.Average (labelLaw P.a P.b χ) (q t)
  transfer : ∀ t, 0 ≤ t →
    (∫ z, (q t z).anchor ∂labelLaw P.a P.b χ) ≤
      E * (1 + ∫ r in a..c, excess S (exp t * r) (L * exp t))
  work : Measurable (rawWork (labelLaw P.a P.b χ) q)

theorem Table.anchored (h : Table P χ q S I β a c E L)
    (hP : P.U = loopProfile S I) (hc : LabelTest χ P.a P.b B)
    (hw : RadiusWindow P a c E L) (hs : StripEntropy S b)
    (hd : DiskExterior S C d) (he : ExteriorMonotone S) :
    AnchoredProfile P χ q S β a c E (marginal P.a P.b B) (2 * separatorBound b C d) L := by
  have hm : labelLaw P.a P.b χ ≪ labelSquare P.a P.b := withDensity_absolutelyContinuous _ _
  refine ⟨?_, Eventually.of_forall fun t => (h.sample t).mono fun _ hu => hu.angle,
    ?_, ?_, h.work⟩
  · intro t
    filter_upwards [h.sample t] with z hz
    rw [hP]
    exact hz.potential hs
  · apply Eventually.of_forall
    intro t
    filter_upwards [h.sample t, hm.ae_le (labelSquare.interior P.a P.b)] with z hz hm'
    exact hz.aligned hs ((exp_le_exp.mpr hm'.2.2.le).trans hw.right)
  · intro t ht
    have hr : (fun z => (q t z).loop.r) =ᵐ[labelLaw P.a P.b χ] (fun z => exp z.2) :=
      (h.sample t).mono fun _ hz => hz.second
    refine ⟨h.finite t ht, (h.sample t).mono fun _ hz => hz.matched,
      (measurable_exp.comp measurable_snd).aemeasurable.congr hr.symm, ?_,
      (h.sample t).mono fun _ hz => hz.info hs hd he, h.transfer t ht⟩
    rw [Measure.map_congr hr]
    exact hw.density hc

end UniqueCFT.Selection.Loop
end
