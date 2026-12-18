module

public import StressTensor.Measurement.Triple.Probe
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! A normalized, compactly supported product probe for the two lattice
shears. The stress test lies inside the ball of radius 1/8, and both
magnetic supports stay outside the ball of radius 1/2. -/

@[expose] public section
noncomputable section
namespace StressTensor.Measurement

open Filter MeasureTheory Metric QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {K : MixedKernel} {Δ : ℝ} {A : Tensor}

abbrev TriplePosition := Point 2 × Config 2 2

def polarizedIntegrand (K : MixedKernel) (A : Tensor) (ρ : RealTest) (f : Fin 2 → RealTest)
    (p : TriplePosition) : ℝ :=
  K 1 2 ![p.1] p.2 ![ρ p.1 • A] * ∏ i, f i (p.2 i)

/-- A fixed compact product probe and its sign in the prescribed kernel. -/
structure PolarizedWindow (K : MixedKernel) (A : Tensor) where
  symmetric : A.IsSymm
  ρ : RealTest
  f : Fin 2 → RealTest
  compact : HasCompactSupport (ρ : Point 2 → ℝ)
  family : IsCompactFamily f
  nonneg : ∀ x, 0 ≤ ρ x
  nonneg_f : ∀ i x, 0 ≤ f i x
  mass : (∫ x, ρ x) = 1
  mass_f : ∀ i, (∫ x, f i x) = 1
  inner : ∀ x ∈ tsupport (ρ : Point 2 → ℝ), ‖x‖ < 1 / 8
  outer : ∀ i, ∀ y ∈ tsupport (f i : Point 2 → ℝ), 1 / 2 < ‖y‖
  separated : ∀ x ∈ tsupport (ρ : Point 2 → ℝ), ∀ y : Config 2 2,
    (∀ i, y i ∈ tsupport (f i : Point 2 → ℝ)) → IsSeparated ![x] y
  integrable : Integrable (polarizedIntegrand K A ρ f) volume
  negative : (∫ p, polarizedIntegrand K A ρ f p) < 0

namespace PolarizedWindow

variable (w : PolarizedWindow K A)

def H (x : Point 2) : Tensor := w.ρ x • A

theorem test : IsTensorTest w.H := by
  refine ⟨w.compact.smul_right (f' := fun _ => A), ?_, ?_⟩
  · intro x
    show (w.H x).transpose = _
    rw [H, Matrix.transpose_smul, w.symmetric.eq]
  intro i k
  exact (w.ρ.smooth _).mul (contDiff_const (c := A i k))

theorem separated_test : ∀ x ∈ tsupport w.H, ∀ y : Config 2 2,
    (∀ i, y i ∈ tsupport (w.f i : Point 2 → ℝ)) → IsSeparated ![x] y :=
  fun x hx => w.separated x (tsupport_smul_subset_left (w.ρ : Point 2 → ℝ)
    (fun _ => A) hx)

theorem smeared_neg {T : StressInsertion} (w : PolarizedWindow T.kernel A)
    (h : AgreesAtSeparation T) : T.smeared 2 w.H w.f < 0 := by
  rw [(h 2 w.f w.family w.H w.test w.separated_test).2]
  exact w.negative

end PolarizedWindow

def probeSignal (K : MixedKernel) (A : Tensor) (p : TriplePosition) : ℝ :=
  K 1 2 ![p.1] p.2 ![A]

private theorem probe_factor (K : MixedKernel) (A : Tensor) (ρ : RealTest)
    (f : Fin 2 → RealTest) (p : TriplePosition) :
    polarizedIntegrand K A ρ f p = ρ p.1 * probeSignal K A p * ∏ i, f i (p.2 i) := by
  have he (A : Tensor) : ![A] = fun _ : Fin 1 => A := by
    funext i
    fin_cases i
    rfl
  unfold polarizedIntegrand probeSignal
  rw [he, he A]
  have h := (K 1 2 ![p.1] p.2).map_smul_univ (fun _ => ρ p.1)
    (fun _ => A)
  simpa only [Fin.prod_univ_one, RingHom.id_apply, smul_eq_mul] using
    congrArg (· * (∏ i, f i (p.2 i))) h

theorem nearby_separated {p : TriplePosition} (hp : IsSeparated ![p.1] p.2) :
    ∀ᶠ q in 𝓝 p, IsSeparated ![q.1] q.2 := by
  have ht (i : Fin 3) :
      Continuous (fun q : TriplePosition => Fin.append ![q.1] q.2 i) := by
    fin_cases i
    · exact continuous_fst
    · exact (continuous_apply (0 : Fin 2)).comp continuous_snd
    · exact (continuous_apply (1 : Fin 2)).comp continuous_snd
  change ∀ᶠ q in 𝓝 p, ∀ i k : Fin 3, Fin.append ![q.1] q.2 i = Fin.append ![q.1] q.2 k → i = k
  refine eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
  by_cases hik : i = k
  · exact Eventually.of_forall fun _ _ => hik
  have hn := ((ht i).sub (ht k)).continuousAt.eventually_ne (sub_ne_zero.mpr (hp.ne hik))
  exact hn.mono fun _ h e => (h (sub_eq_zero.mpr e)).elim

theorem signal_continuous (hs : IsSmoothOffDiagonal K) (A : Tensor)
    {p : TriplePosition} (hp : IsSeparated ![p.1] p.2) : ContinuousAt (probeSignal K A) p := by
  have hc : Continuous (fun q : TriplePosition => (![q.1], q.2)) := by
    refine Continuous.prodMk (continuous_pi fun i => ?_) continuous_snd
    fin_cases i
    exact continuous_fst
  exact ((hs 1 2 ![A]).continuousOn (![p.1], p.2) hp).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hc.tendsto p, nearby_separated hp⟩)

private theorem bump_at (x : Point 2) {r : ℝ} (hr : 0 < r) :
    ∃ g : RealTest, HasCompactSupport (g : Point 2 → ℝ) ∧ (∀ y, 0 ≤ g y) ∧
      (∫ y, g y) = 1 ∧ g x ≠ 0 ∧ tsupport (g : Point 2 → ℝ) ⊆ closedBall x r := by
  let b : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨b.hasCompactSupport_normed.toSchwartzMap (b.contDiff_normed (μ := volume)),
    b.hasCompactSupport_normed, b.nonneg_normed, b.integral_normed, ?_, ?_⟩
  · change x ∈ Function.support (b.normed volume)
    rw [b.support_normed_eq]
    exact mem_ball_self hr
  · exact (b.tsupport_normed_eq (μ := volume)).subset

/-- A negative value at any isolated triple inside the prescribed regions
produces a fixed, spatially separated response of unit-mass test functions. -/
theorem exists_polarized_window (hA : A.IsSymm) {center : TriplePosition}
    (hsep : IsSeparated ![center.1] center.2)
    (hin : ‖center.1‖ < 1 / 8) (hout : ∀ i, 1 / 2 < ‖center.2 i‖)
    (hvalue : probeSignal K A center < 0)
    (hs : ∀ {p : TriplePosition}, IsSeparated ![p.1] p.2 → ContinuousAt (probeSignal K A) p) :
    Nonempty (PolarizedWindow K A) := by
  have ht := (hs hsep).tendsto.eventually_lt_const hvalue
  have hx : ∀ᶠ p in 𝓝 center, ‖p.1‖ < 1 / 8 :=
    (continuous_fst.norm.tendsto center).eventually_lt_const hin
  have hy : ∀ᶠ p in 𝓝 center, ∀ i : Fin 2, 1 / 2 < ‖p.2 i‖ :=
    eventually_all.mpr fun i => (((continuous_apply i).comp (continuous_snd (X := Point 2)
      (Y := Config 2 2))).norm.tendsto center).eventually_const_lt (hout i)
  obtain ⟨r, hr, hrange⟩ := nhds_basis_closedBall.mem_iff.mp
    ((nearby_separated hsep).and (ht.and (hx.and hy)))
  obtain ⟨ρ, hρ, hρp, hρm, hρc, hρs⟩ := bump_at center.1 hr
  choose f hf hfp hfm hfc hfs using fun i => bump_at (center.2 i) hr
  have hcover (x : Point 2) (hx : x ∈ tsupport (ρ : Point 2 → ℝ)) (y : Config 2 2)
      (hy : ∀ i, y i ∈ tsupport (f i : Point 2 → ℝ)) : (x, y) ∈ closedBall center r := by
    rw [mem_closedBall, Prod.dist_eq]
    exact max_le (hρs hx) ((dist_pi_le_iff hr.le).mpr fun i => hfs i (hy i))
  have hcent (i) : center.2 i ∈ tsupport (f i : Point 2 → ℝ) :=
    subset_tsupport _ (hfc i)
  let G := polarizedIntegrand K A ρ f
  have hsupport : tsupport G ⊆ closedBall center r := by
    refine closure_minimal (fun p hp => ?_) isClosed_closedBall
    have he : G p ≠ 0 := hp
    rw [show G p = _ from probe_factor K A ρ f p] at he
    exact hcover _ (subset_tsupport _ (left_ne_zero_of_mul (left_ne_zero_of_mul he))) _
      (fun i => subset_tsupport _ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul he)
        i (Finset.mem_univ i)))
  have hcompact : HasCompactSupport G :=
    (isCompact_closedBall center r).of_isClosed_subset (isClosed_tsupport _) hsupport
  have hc : Continuous G := by
    refine continuous_of_tsupport fun p hp => ?_
    have hsig := hs (hrange (hsupport hp)).1
    have hprod : Continuous (fun q : TriplePosition => ∏ i, f i (q.2 i)) :=
      continuous_finsetProd _ fun i _ => (f i).continuous.comp
        ((continuous_apply i).comp continuous_snd)
    rw [show G = _ from funext (probe_factor K A ρ f)]
    exact (((ρ.continuous.comp continuous_fst).continuousAt).mul hsig).mul hprod.continuousAt
  have hneg : 0 ≤ -G := by
    intro p
    change 0 ≤ -(G p)
    rw [neg_nonneg]
    by_cases he : G p = 0
    · exact he.le
    have hn := (hrange (hsupport (subset_tsupport _ he))).2.1
    rw [show G p = _ from probe_factor K A ρ f p]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (hρp _) hn.le) (Finset.prod_nonneg fun i _ => hfp i _)
  have h0 : (-G) center ≠ 0 := by
    change -(G center) ≠ 0
    rw [show G center = _ from probe_factor K A ρ f center]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hρc hvalue.ne)
      (Finset.prod_ne_zero_iff.mpr fun i _ => hfc i))
  have hpos := hc.neg.integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ := volume)
    hcompact.neg hneg h0
  refine ⟨⟨hA, ρ, f, hρ, hf, hρp, hfp, hρm, hfm, ?_, ?_, ?_,
    hc.integrable_of_hasCompactSupport hcompact, ?_⟩⟩
  · exact fun x hx => (hrange (hcover x hx center.2 hcent)).2.2.1
  · intro i y hy
    let w := Function.update center.2 i y
    have hw (k) : w k ∈ tsupport (f k : Point 2 → ℝ) := by
      by_cases hk : k = i
      · subst k; simpa only [w, Function.update_self] using hy
      simpa only [w, Function.update_of_ne hk] using hcent k
    have hb := (hrange (hcover center.1 (subset_tsupport _ hρc) w hw)).2.2.2 i
    simpa only [w, Function.update_self] using hb
  · exact fun x hx y hy => (hrange (hcover x hx y hy)).1
  · simpa only [Pi.neg_apply, integral_neg, neg_pos] using hpos

/-- Antipodal probes only require a magnetic point outside the exterior
radius. The test centers and radii need not depend on the mesh. -/
theorem exists_antipodal_window (hA : A.IsSymm) {x : Point 2}
    (hx : (0 : Point 2) ≠ x) (hy : (0 : Point 2) ≠ -x) (hxy : x ≠ -x)
    (hout : 1 / 2 < ‖x‖)
    (hvalue : K 1 2 ![0] ![x, -x] ![A] < 0)
    (hs : ∀ {p : TriplePosition}, IsSeparated ![p.1] p.2 → ContinuousAt (probeSignal K A) p) :
    Nonempty (PolarizedWindow K A) := by
  refine exists_polarized_window (center := (0, ![x, -x])) hA
    (separated_triple hx hy hxy) (by norm_num) ?_ hvalue hs
  intro i
  fin_cases i
  · exact hout
  · change 1 / 2 < ‖-x‖
    rwa [norm_neg]

abbrev ProbeWindow (K : MixedKernel) (j : Fin 3) := PolarizedWindow K (symmetricProbe j)

abbrev probeIntegrand (K : MixedKernel) (j : Fin 3) := polarizedIntegrand K (symmetricProbe j)

theorem exists_probe_window (h3 : HasMagneticThreePoint Δ K) (hd : 0 < Δ)
    (hs : IsSmoothOffDiagonal K) (j : Fin 3) (hj : j = 0 ∨ j = 1) :
    Nonempty (ProbeWindow K j) := by
  obtain ⟨hx, hy, hxy⟩ := diagonalPoint_ne
  refine exists_antipodal_window (symmetricProbe_symm j) hx hy hxy ?_
    (symmetricProbe_neg h3 hd j hj) (fun h => signal_continuous hs _ h)
  refine lt_of_lt_of_le ?_ (norm_le_pi_norm diagonalPoint 0)
  norm_num [diagonalPoint]

end StressTensor.Measurement
end
