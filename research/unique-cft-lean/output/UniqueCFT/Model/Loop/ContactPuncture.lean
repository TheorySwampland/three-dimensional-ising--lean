module

public import UniqueCFT.Model.Loop.Puncture
public import UniqueCFT.Model.Loop.Contract
public import UniqueCFT.Conformal.Modular.Table.Jump
import UniqueCFT.Conformal.FiniteChain.GNS
import Mathlib.Tactic.Linarith

/-!
An exact bounded region remains exact after removing a strictly
interior star-shaped hole. Choose a neighborhood of the hole at a
continuity width of two monotone families. In the punctured family
a small expansion about the center moves the inner rim off the hole.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Set Metric Filter Bornology Narrow Entropy Entropy.Sweep Entropy.Pulse
open GNS.Spectrum Geometry.Wedge Modular.Table
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {α : ℝ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}
    {X D : Set ℂ} {c : ℂ} {u v : ℝ}

private theorem shell_inhabited (hx : X.Nonempty) (hb : IsBounded X) (hu : 0 < u) :
    (thickening u X \ closure X).Nonempty := by
  by_contra hn
  have he : thickening u X = closure X :=
    Subset.antisymm (fun z hz => by_contra fun hh => hn ⟨z,hz,hh⟩)
      (closure_subset_thickening hu _)
  have hc : IsClopen (closure X) := ⟨isClosed_closure,he ▸ isOpen_thickening⟩
  exact hb.isCompact_closure.ne_univ (hc.eq_univ (hx.mono subset_closure))

private theorem homothety_cancel {s : ℝ} (hs : 0 < s) (c z : ℂ) :
    s⁻¹ • (s • z - (s-1) • c) - (s⁻¹-1) • c = z := by
  rw [smul_sub,inv_smul_smul₀ hs.ne',smul_smul,← sub_add_eq_sub_sub,← add_smul,
    mul_sub,inv_mul_cancel₀ hs.ne',mul_one,sub_add_sub_cancel,sub_self,zero_smul,sub_zero]

private theorem shell_near (hb : IsBounded X) (ho : IsOpen D) (hi : closure X ⊆ D)
    (c : ℂ) : ∀ᶠ s : ℝ in 𝓝 1, ∀ z ∈ closure X, s • z - (s-1) • c ∈ D := by
  have hc : Continuous (fun p : ℝ × ℂ => p.1 • p.2 - (p.1-1) • c) := by fun_prop
  obtain ⟨A,E,ha,_,ht,he,hm⟩ := generalized_tube_lemma (isCompact_singleton (x := (1:ℝ)))
    hb.isCompact_closure (ho.preimage hc) (by
      rintro ⟨s,z⟩ ⟨hs,hz⟩
      change s = 1 at hs
      subst s
      simpa only [mem_preimage,one_smul,sub_self,zero_smul,sub_zero] using hi hz)
  filter_upwards [ha.mem_nhds (ht (mem_singleton _))] with s hs z hz
  exact hm (show (s,z) ∈ A ×ˢ E from ⟨hs,he hz⟩)

private theorem shell_moves (hb : IsBounded X) (hu : 0 < u) (hv : u < v)
    (c : ℂ) : ∀ᶠ s : ℝ in 𝓝[<] 1, ∀ z ∈ closure (thickening u X),
      s⁻¹ • z - (s⁻¹-1) • c ∈ thickening v X := by
  have hi := (closure_thickening_subset_cthickening u X).trans
    (cthickening_subset_thickening' (hu.trans hv) hv X)
  have hp := shell_near (X := thickening u X) hb.thickening isOpen_thickening hi c
  have ht : Tendsto (fun s : ℝ => s⁻¹) (𝓝[<] 1) (𝓝 1) := by
    simpa only [inv_one] using
      (continuousAt_inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Iio 1))
  exact ht.eventually hp

private theorem shell_exact (h : FixedArmLimit hμ hR α t)
    (hx : IsOpen X) (hn : X.Nonempty) (hb : IsBounded X) (hu : 0 < u)
    (hi : Curve.Inset X c)
    (hr : RightRegular (fun v => planeNet (completedGround hμ hR).net
      (thickening v X \ closure X)) u) :
    Curve.Exact (planeNet (completedGround hμ hR).net) (thickening u X \ closure X) := by
  obtain ⟨_,hs⟩ := h.scale
  have ho : IsOpen (thickening u X \ closure X) := isOpen_thickening.sdiff isClosed_closure
  have he : closure (thickening u X \ closure X) ⊆ Xᶜ :=
    closure_minimal (fun _ hz hn => hz.2 (subset_closure hn)) hx.isClosed_compl
  apply hr.2
  rintro _ ⟨v,hv,rfl⟩
  apply (GNS.contraction_limit hR hs c).inv.closed
  filter_upwards [shell_moves hb hu hv c,hi,
    (eventually_gt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with s hs' hin hp
  let f (z : ℂ) := s • z - (s-1) • c
  let g (z : ℂ) := s⁻¹ • z - (s⁻¹-1) • c
  let W := g ⁻¹' (thickening v X \ closure X)
  have hw : IsOpen W := (isOpen_thickening.sdiff isClosed_closure).preimage (by unfold g; fun_prop)
  have hsub : closure (thickening u X \ closure X) ⊆ W := by
    intro z hz
    refine ⟨hs' z (closure_mono sdiff_subset hz),?_⟩
    intro ht
    apply he hz
    have hgf : f (g z) = z := by
      simpa only [inv_inv] using homothety_cancel (inv_pos.mpr hp) c z
    exact hgf ▸ (show f (g z) ∈ X from hin _ ht)
  have hk := GNS.completed_buffer hμ hR (hb.thickening.subset sdiff_subset) hw
    ((shell_inhabited hn hb hu).mono (subset_closure.trans hsub)) hsub
  have hm := GNS.contraction_on_open hμ hR hs c hp hw
  have hh : f ⁻¹' W = thickening v X \ closure X := by
    ext z
    simp only [W,f,g,mem_preimage,homothety_cancel hp]
  change conjugate (GNS.contraction hR hs c s)
    (planeNet (completedGround hμ hR).net (f ⁻¹' W)) = _ at hm
  rw [hh] at hm
  rw [← hm] at hk
  simpa only [conjugate_inv] using conjugate_mono (GNS.contraction hR hs c s)⁻¹ hk

theorem exact_cutout (h : FixedArmLimit hμ hR α t)
    (ho : IsOpen D) (hb : IsBounded D)
    (he : Curve.Exact (planeNet (completedGround hμ hR).net) D)
    (hx : IsOpen X) (hc : CurveCover (frontier X)) (hi : closure X ⊆ D)
    (ht : Curve.Inset X c) :
    Curve.Exact (planeNet (completedGround hμ hR).net) (D \ closure X) := by
  rcases X.eq_empty_or_nonempty with h₀|hn
  · simpa only [h₀,closure_empty,sdiff_empty] using he
  have hx' := hb.subset (subset_closure.trans hi)
  obtain ⟨δ,hδ,hsub⟩ := hx'.isCompact_closure.exists_thickening_subset_open ho hi
  rw [thickening_closure] at hsub
  let M := planeNet (completedGround hμ hR).net
  have hm : Monotone M := (GNS.completed_local hμ hR).isotone
  have h₁ : Monotone (fun s : ℝ => M (thickening s X)) :=
    fun _ _ huv => hm (thickening_mono huv X)
  have h₂ : Monotone (fun s : ℝ => M (thickening s X \ closure X)) :=
    fun _ _ huv => hm (sdiff_subset_sdiff_left (thickening_mono huv X))
  obtain ⟨u,hr,hu⟩ := ((countable_jump h₁).union (countable_jump h₂)).dense_compl ℝ
    |>.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hδ)
  have hr₁ : RightRegular (fun s : ℝ => M (thickening s X)) u :=
    by_contra fun hu => hr (Or.inl hu)
  have hr₂ : RightRegular (fun s : ℝ => M (thickening s X \ closure X)) u :=
    by_contra fun hu => hr (Or.inr hu)
  have hp : Curve.Exact M (thickening u X) := by
    apply hr₁.2
    rintro _ ⟨v,hv,rfl⟩
    have hs : closure (thickening u X) ⊆ thickening v X :=
      (closure_thickening_subset_cthickening _ _).trans
        (cthickening_subset_thickening' (hu.1.trans hv) hv _)
    exact GNS.completed_buffer hμ hR hx'.thickening isOpen_thickening
      (hn.mono (subset_closure.trans (closure_subset_thickening (hu.1.trans hv) X))) hs
  exact GNS.exact_puncture hμ hR isOpen_thickening ho hx hb
    ((thickening_mono hu.2.le X).trans hsub) (closure_subset_thickening hu.1 X)
    hc hp he (shell_exact h hx hn hx' hu.1 ht hr₂)

end UniqueCFT.FixedArmLimit
end
