module

public import StressTensor.IsingIII.RealTime.Distribution.Edge
public import UniqueCFT.Field.Spectrum.Positive
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! Moving a suffix of a joint word acts in one gap by the original
spacetime translations. For product tests the cut is a Hilbert space
matrix element. Uniform convergence on closed gaps extends the
one-dimensional spectral condition to every joint Schwartz test. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Spectrum

open Filter MeasureTheory FourierTransform
open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped FourierTransform InnerProductSpace Topology SchwartzMap

variable {R : WightmanFamily 2} {n : ℕ}

def slot (k : Fin n) (a : Point 2) (i : Fin n) : Tube.PointC :=
  if i = k then Tube.realPoint a else 0

theorem slot_closed (k : Fin n) (a : Point 2) (i : Fin n) : slot k a i ∈ Tube.closed := by
  unfold slot
  split
  · exact Tube.real_closed a
  exact Tube.closed_zero

theorem slot_continuous (k : Fin n) : Continuous (slot k) := by
  apply continuous_pi
  intro i
  unfold slot
  split
  · exact continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)
  exact continuous_const

theorem slot_tail_zero (a : Point 2) :
    Fin.tail (slot (0 : Fin (n+1)) a) = 0 := by
  funext i
  simp [Fin.tail,slot]

theorem slot_tail_succ (k : Fin n) (a : Point 2) :
    Fin.tail (slot k.succ a) = slot k a := by
  funext i
  simp [Fin.tail,slot]

/-- The vectors witnessing the coefficient are independent of the
translation, including in a null direction. -/
theorem cut (P : Fin n → PointMatrix R) (hP : ∀ j, (P j).Hermitian)
    (f : Fin n → 𝓢(Point 2, ℂ)) (k : Fin n) {x : GNS.space R} (hx : Smooth R x) :
    ∃ u v : GNS.space R, ∀ a : Point 2,
      ⟪x, Word.vector P f (slot k a)⟫_ℂ = ⟪u, GNS.translation R a v⟫_ℂ := by
  induction n generalizing x with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    let y := (P 0).field (Oscillation.conjugate (f 0)) x
    have hy : Smooth R y := (P 0).smooth _ hx
    have ht (k : Fin (n+1)) (a : Point 2) :
        ⟪x, Word.vector P f (slot k a)⟫_ℂ =
          ⟪y, Tube.Z R (slot k a 0)
            (Word.vector (Fin.tail P) (Fin.tail f) (Fin.tail (slot k a)))⟫_ℂ := by
      rw [Word.vector_succ]
      exact (hP 0).pair _ hx (Tube.smooth_Z R (slot_closed k a 0)
        (Word.smooth (Fin.tail P) _ (fun j => slot_closed k a j.succ)))
    cases k using Fin.cases with
    | zero =>
      refine ⟨y,Word.vector (Fin.tail P) (Fin.tail f) 0,fun a => ?_⟩
      rw [ht,slot_tail_zero,show slot (0 : Fin (n+1)) a 0 = Tube.realPoint a by simp [slot],
        Tube.Z_real]
    | succ k =>
      obtain ⟨u,v,hv⟩ := ih (Fin.tail P) (fun i => hP i.succ) (Fin.tail f) k hy
      refine ⟨u,v,fun a => ?_⟩
      rw [ht,slot_tail_succ,show slot k.succ a 0 = 0 by simp [slot,(Fin.succ_ne_zero k).symm],Tube.Z_zero,hv]

variable (P : Fin n → PointMatrix R) (k : Fin n) (e : Point 2)

def orbit (t : ℝ) : Test 2 n →L[ℂ] ℂ :=
  Word.distribution P (slot k (t • e)) (slot_closed _ _)

theorem orbit_product (f : Fin n → 𝓢(Point 2, ℂ)) (t : ℝ) :
    orbit P k e t (SchwartzMap.productTensor f) =
      Word.scalar P f (slot k (t • e)) :=
  Word.distribution_product P _ _ _

theorem orbit_continuous (F : Test 2 n) : Continuous fun t => orbit P k e t F := by
  have ht : Continuous (fun t : ℝ => slot k (t • e)) :=
    (slot_continuous k).comp (continuous_id.smul continuous_const)
  exact ((Word.pairing_continuous P F).comp_continuous ht
    (fun t => slot_closed k (t • e))).congr fun t =>
      Word.pairing_closed P F (slot_closed k (t • e))

theorem orbit_integrable (g : 𝓢(ℝ, ℂ)) (F : Test 2 n) :
    Integrable (fun t : ℝ => g t * orbit P k e t F) := by
  obtain ⟨C,hC⟩ := Word.distribution_bounded P F
  refine ((g.integrable (μ := volume)).norm.mul_const C).mono'
    (g.continuous.mul (orbit_continuous P k e F)).aestronglyMeasurable ?_
  refine Eventually.of_forall fun t => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC ⟨_,slot_closed k (t • e)⟩) (norm_nonneg _)

/-- Approximation is uniform even for unbounded real translations.
The dominating function needs only the Fourier transform of a single
Schwartz function on the translation line. -/
theorem orbit_limit (g : 𝓢(ℝ, ℂ)) {F : Test 2 n} {G : ℕ → Test 2 n}
    (hg : Tendsto G atTop (𝓝 F)) :
    Tendsto (fun m => ∫ t : ℝ, g t * orbit P k e t (G m)) atTop
      (𝓝 (∫ t : ℝ, g t * orbit P k e t F)) := by
  obtain ⟨C,hC⟩ := Word.distribution_bounded P F
  have hu := Metric.tendstoUniformlyOn_iff.mp (Word.pairing_uniform P hg) 1 one_pos
  refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖g t‖ * (C+1))
    (Eventually.of_forall fun m => (orbit_integrable P k e g (G m)).aestronglyMeasurable)
    ?_ ((g.integrable (μ := volume)).norm.mul_const _)
    (Eventually.of_forall fun t => (((orbit P k e t).continuous.tendsto F).comp hg).const_mul _)
  filter_upwards [hu] with m hm
  refine Eventually.of_forall fun t => ?_
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hd := hm _ (slot_closed k (t • e))
  rw [Word.pairing_closed P _ (slot_closed k (t • e)),
    Word.pairing_closed P _ (slot_closed k (t • e))] at hd
  have hb : ‖orbit P k e t F‖ ≤ C := hC ⟨_,slot_closed k (t • e)⟩
  have ht : dist (orbit P k e t F) (orbit P k e t (G m)) < 1 := hd
  have h := norm_sub_norm_le (orbit P k e t (G m)) (orbit P k e t F)
  rw [dist_comm,dist_eq_norm] at ht
  linarith only [h,hb,ht]

variable (hP : ∀ j, (P j).Hermitian) (he : e ∈ closedFutureCone 2)
    (g : 𝓢(ℝ, ℂ)) (hg : ∀ t, 0 ≤ t → g t = 0)

include hP he hg

theorem orbit_span {F : Test 2 n} (hF : F ∈ Word.productSpan n) :
    (∫ t : ℝ, 𝓕 g t * orbit P k e t F) = 0 := by
  unfold Word.productSpan at hF
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨f,rfl⟩ := hF
    obtain ⟨u,v,h⟩ := cut P hP f k (show Smooth R (GNS.vacuum R) from
      GNS.vector_smooth R Diamond.time [])
    simp_rw [orbit_product, Word.scalar, h]
    change (∫ t : ℝ, 𝓕 g t * ⟪u,(GNS.timeGroup R e).U t v⟫_ℂ) = _
    rw [← inner_packet, positiveSpectrum R e he g hg, zero_apply,
      inner_zero_right]
  | zero => simp
  | add F H _ _ hF hH =>
    simp_rw [map_add, mul_add]
    rw [integral_add (orbit_integrable P k e (𝓕 g) F) (orbit_integrable P k e (𝓕 g) H),
      hF,hH,zero_add]
  | smul c F _ hF =>
    simp_rw [map_smul, smul_eq_mul, mul_left_comm _ c]
    rw [integral_const_mul,hF,mul_zero]

theorem orbit_negative (F : Test 2 n) :
    (∫ t : ℝ, 𝓕 g t * orbit P k e t F) = 0 := by
  obtain ⟨G,hG,ht⟩ := Word.test_approximation F
  exact tendsto_nhds_unique (orbit_limit P k e (𝓕 g) ht)
    (tendsto_const_nhds.congr fun m => (orbit_span P k e hP he g hg (hG m)).symm)

end StressTensor.IsingIII.RealTime.Spectrum
end
