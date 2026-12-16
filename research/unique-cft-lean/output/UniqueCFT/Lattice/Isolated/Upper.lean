module

public import UniqueCFT.Lattice.Isolated.Bound
public import UniqueCFT.Lattice.ContactTransfer.Actual
public import UniqueCFT.Lattice.Strip.Window.Actual

/-! The exterior reading needed for a single cut can first be truncated
at any fixed distance. Its weak limit commutes with the smaller bounded
window, without an exact duality assumption on its boundary. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Isolated

open Entropy Entropy.Sweep StripWindow ContactTransfer Entropy.Planar PulseWord.Algebra
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Filter MeasureTheory Metric Set
open Coupling (globalGerm)

variable {ν : CriticalState} {p : NormalizationTest} {a N : ℕ → ℝ} {μ : FieldLaw}
    (D : Records μ) (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hN : Tendsto N atTop atTop) (ha : ∀ᶠ n in atTop, a n = (N n)⁻¹)
    {X Y B₁ B : Set ℂ}

include hμ hN ha

theorem locates {Z V : Set ℂ} (hx : Window X) (hz : Window Z)
    (hy : IsOpen Y) (hy' : Bornology.IsBounded Y)
    (hv : IsOpen V) (hv' : Bornology.IsBounded V)
    (hxy : closure X ⊆ Y) (hzv : closure Z ⊆ V) (hd : Disjoint Y V)
    {ω : Circle × ℂ} (hω : ω.2 ∈ cell) :
    Locates (fun n => pair (magnify (N n) X) (magnify (N n) Z) ω)
      (vacuum globalGerm μ.toMeasure) (D.net Y) (D.net V) := by
  let P := fun n => pair (magnify (N n) X) (magnify (N n) Z) ω
  obtain ⟨d, hd', hi⟩ := exists_inside_thickening hy hy' hxy
  obtain ⟨t, ht, hj⟩ := exists_inside_thickening hv hv' hzv
  let U := thickening (d/2) X
  let W := thickening (t/2) Z
  have hu : closure U ⊆ Y := hi _ (half_lt_self hd')
  have hw : closure W ⊆ V := hj _ (half_lt_self ht)
  have hp : Germ.Within a (fun n => (P n).first) (rotation ω.1 ⁻¹' U) := by
    apply within_of_margin hN ha hω isOpen_thickening hx.bounded
      (closure_subset_thickening (half_pos hd') _)
    filter_upwards [hN.eventually (eventually_gt_atTop 0)] with n hn
    exact fun _ hi' => (mem_magnify_iff hn).mp ((mem_sites (hx.magnify hn).bounded).mp hi')
  have hq : Germ.Within a (fun n => (P n).second) (rotation ω.1 ⁻¹' W) := by
    apply within_of_margin hN ha hω isOpen_thickening hz.bounded
      (closure_subset_thickening (half_pos ht) _)
    filter_upwards [hN.eventually (eventually_gt_atTop 0)] with n hn
    exact fun _ hj' => (mem_magnify_iff hn).mp
      ((mem_sites (hz.magnify hn).bounded).mp (Finset.mem_sdiff.mp hj').1)
  have hc := (rotation ω.1).continuous
  have hl := (rotation ω.1).isometry.antilipschitzWith
  have he := (localization_of_limit (ν := ν) D hμ).within_open (P := P) (norm_vacuum _ _)
    D.isotone (hy.preimage hc) (hv.preimage hc) (hd.preimage _)
    (isOpen_thickening.preimage hc) (isOpen_thickening.preimage hc)
    (hl.isBounded_preimage (hy'.subset (subset_closure.trans hu)))
    (hl.isBounded_preimage (hv'.subset (subset_closure.trans hw)))
    ((hc.closure_preimage_subset _).trans (preimage_mono hu))
    ((hc.closure_preimage_subset _).trans (preimage_mono hw)) hp hq
  obtain ⟨u, hu', hm⟩ := (D.rigid_of_limit (ν := ν) hμ).rotate ω.1
  rw [hm _ hy hy', hm _ hv hv'] at he
  apply Locates.of_conjugate u
  rwa [hu']

theorem upper (hX : Window X) (hy : IsOpen Y) (hy' : Bornology.IsBounded Y)
    (h1 : IsOpen B₁) (hb : IsOpen B) (hb' : Bornology.IsBounded B)
    (hxy : closure X ⊆ Y) (hy1 : closure Y ⊆ B₁) (h1b : closure B₁ ⊆ B) (L : ℝ)
    (hf : FiniteInfo (vacuum globalGerm μ.toMeasure) (D.net Y) (D.net B₁).commutant)
    {z : ℝ} (hz : mutualInfo (vacuum globalGerm μ.toMeasure) (D.net Y)
      (D.net B₁).commutant < z) :
    ∀ᵐ ω ∂law, ∀ᶠ n in atTop,
      (pair (magnify (N n) X) (magnify (N n) (ball 0 L \ B)) ω).cost ν < z := by
  let Z := ball (0 : ℂ) L \ B
  let V := ball (0 : ℂ) (L+1) \ closure B₁
  have hZ : Window Z := (window_ball _ _).sdiff ⟨hb.measurableSet,hb'⟩
  have hV : IsOpen V := isOpen_ball.sdiff isClosed_closure
  have hV' : Bornology.IsBounded V := isBounded_ball.subset sdiff_subset
  have hZV : closure Z ⊆ V := by
    unfold V
    rw [sdiff_eq]
    apply subset_inter
    · exact (closure_mono sdiff_subset).trans (closure_ball_subset_closedBall.trans
        (closedBall_subset_ball (lt_add_one L)))
    · exact (closure_minimal (show Z ⊆ Bᶜ from fun _ hz' => hz'.2)
        hb.isClosed_compl).trans (compl_subset_compl.mpr h1b)
  have hdis : Disjoint V B₁ := disjoint_left.mpr fun _ hv hm => hv.2 (subset_closure hm)
  have hd : Disjoint Y V := hdis.symm.mono_left (subset_closure.trans hy1)
  have hc : D.net V ≤ (D.net B₁).commutant := (D.local_of_limit (ν := ν) hμ).locality hdis
  obtain ⟨C, hC⟩ := controlled ν hN hX h1 (hxy.trans (subset_closure.trans hy1))
  filter_upwards [ae_mem_cell] with ω hω
  exact upper_of_integrable ν (norm_vacuum _ _)
    (hC (fun _ => Z) (fun _ => hZ) (fun _ => (hdis.mono_left
      (subset_closure.trans hZV)).symm) ω)
    ((locates D hμ hN ha hX hZ hy hy' hV hV' hxy hZV hd hω).mono le_rfl hc) hf hz

end UniqueCFT.Isolated
end
