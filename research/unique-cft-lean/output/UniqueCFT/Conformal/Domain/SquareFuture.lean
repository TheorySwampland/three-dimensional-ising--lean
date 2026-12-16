module

public import UniqueCFT.Conformal.Domain.SquarePhysical
public import UniqueCFT.Conformal.Domain.TraceMajorant
public import UniqueCFT.Conformal.Spectrum.Actual
public import UniqueCFT.Field.Coupling.ShiftLp

/-! The receiving vector is an arbitrary translated plane reading.
It is measurable in a whole thin slab about time t. A single initial
spatial cell can therefore use the separated L² comparison. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane

open Filter MeasureTheory Set Metric Coupling QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory GNS.Spectrum
open scoped Topology

attribute [local instance] Wick.plane_le

def cell (p : Place) (t : ℝ) : Set (Point 2) :=
  {x | |x 0| ≤ t/8 ∧ foot x ∈ closedBall p t}

def far (t : ℝ) : Set (Point 2) :=
  (fun x => x + timeShiftVec 2 t) '' thickening (t/8) (planeLift '' univ)

variable {p : Place} {t : ℝ}

theorem gap_cell (p : Place) (ht : 0 < t) : Gap 4 (t/2) (cell p t) (far t) := by
  refine ⟨half_pos ht,?_,?_⟩
  · intro x hx y hy
    have hs := (dist_triangle_right (foot x) (foot y) p).trans
      (add_le_add (mem_closedBall.mp hx.2) (mem_closedBall.mp hy.2))
    apply (dist_pi_le_iff (by positivity)).mpr
    intro i
    cases i using Fin.cases
    · rw [Real.dist_eq, abs_le]
      obtain ⟨a,b⟩ := abs_le.mp hx.1
      obtain ⟨c,d⟩ := abs_le.mp hy.1
      norm_num
      constructor <;> linarith
    · rename_i i
      exact ((dist_le_pi_dist (foot x) (foot y) i).trans hs).trans (by norm_num; linarith)
  · rintro x hx _ ⟨y,hy,rfl⟩
    obtain ⟨_,⟨z,_,rfl⟩,he⟩ := mem_thickening_iff.mp hy
    have ha := (dist_le_pi_dist y (planeLift z) 0).trans_lt he
    have hb : |y 0| < t/8 := by simpa [planeLift,Real.dist_eq] using ha
    refine le_trans ?_ (dist_le_pi_dist _ _ 0)
    dsimp only
    rw [Real.dist_eq, Pi.add_apply, Wick.timeVec_zero]
    exact le_trans (by linarith [(abs_lt.mp hb).1,(abs_le.mp hx.1).2]) (le_abs_self _)

theorem support_cell {u : trials} {B : ℝ} (hu : Placed u p t B) (P : Profile) :
    ∀ᶠ n in atTop, tsupport (P.test u n : Point 2 → ℝ) ⊆ cell p t := by
  have ht := hu.pos
  filter_upwards [HeatField.scale_tendsto.eventually_le_const
    (by positivity : 0 < t/8)] with n hn
  intro x hx
  obtain ⟨⟨r,z⟩, ⟨hr,hz⟩,rfl⟩ := P.support_layer u n hx
  have hv := P.support n hr
  have hs : tsupport u.val ⊆ closedBall p t :=
    closure_minimal (fun x hx => hu.support x hx) isClosed_closedBall
  change |join r z 0| ≤ t/8 ∧ foot (join r z) ∈ closedBall p t
  rw [join_zero,foot_join]
  exact ⟨(abs_of_pos hv.1).trans_le (hv.2.le.trans hn),hs hz⟩

variable {ν : CriticalState} {q : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν q a μ)
    (hR : IsWightmanReconstruction μ R)

theorem receiving_record (ht : 0 < t) (x : GNS.space R) :
    ∃ g ∈ lpMeas ℝ ℝ (localField (far t)) 2 μ.toMeasure,
      (g : TemperedField → ℝ) =ᵐ[μ.toMeasure] fun z => ‖Wick.receiving hμ hR t x z‖ := by
  let v := Wick.identification hμ hR x
  let y := (Lp.memLp v.val).norm.toLp _
  have hy : (y : TemperedField → ℝ) =ᵐ[μ.toMeasure] fun z => ‖v.val z‖ :=
    (Lp.memLp v.val).norm.coeFn_toLp
  have hm : y ∈ lpMeas ℝ ℝ globalGerm 2 μ.toMeasure :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr
      ((continuous_norm.comp_aestronglyMeasurable (lpMeas.aestronglyMeasurable v)).congr hy.symm)
  have hv := (localGerm_le_planeGerm univ).trans
    (planeGerm_le_localField univ (by positivity : 0 < t/8))
  refine ⟨_,shiftLp_local hμ (timeShiftVec 2 t) (Entropy.Kosaki.lpMeas_mono _ hv hm), ?_⟩
  have hp := shift_preserving hμ (timeShiftVec 2 t)
  exact ((Lp.coeFn_compMeasurePreserving y hp).trans
    (hp.quasiMeasurePreserving.ae_eq_comp hy)).trans
      ((Lp.coeFn_compMeasurePreserving v.val hp).symm.mono fun _ h => congrArg norm h)

include hμ hR in
theorem exists_cell_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ}, 0 < t → ∀ (p : Place) (f : Lp ℝ 2 μ.toMeasure),
      f ∈ lpMeas ℝ ℝ (localField (cell p t)) 2 μ.toMeasure → ∀ x : GNS.space R,
      JointBound f (Wick.receiving hμ hR t x) (C * ‖f‖ * ‖x‖) := by
  obtain ⟨C,hC,h⟩ := exists_square ν 4 (by decide)
  refine ⟨Real.sqrt C,Real.sqrt_nonneg _,?_⟩
  intro t ht p f hf x
  obtain ⟨g,hg,he⟩ := receiving_record hμ hR ht x
  have hb := (h hμ (gap_cell p ht) hf hg).jointBound (zero_le_one.trans hC) he
  rwa [Wick.receiving_norm] at hb

end UniqueCFT.Diamond.Domain.Magnetic.Plane
end
