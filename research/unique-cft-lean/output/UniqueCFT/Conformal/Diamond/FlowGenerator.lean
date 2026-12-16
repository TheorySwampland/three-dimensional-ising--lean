module

public import UniqueCFT.Conformal.Diamond.WordFlow
public import UniqueCFT.Field.GNS.Derivative
public import UniqueCFT.Conformal.Domain.Group
import UniqueCFT.Field.GNS.Parameter

/-! Strong generators on single insertions. A smooth change of coordinates
transports the pointwise tangent at zero to every time. Differentiating
in the Schwartz topology then gives the Hilbert-space derivative. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.WordFlow

open QFTInfra.Foundation QFTInfra.WightmanAxiom Filter
open scoped ContDiff Topology

variable {d : ℕ} [NeZero d] {R : WightmanFamily d}
    (g : WordFlow R) {a : ℝ → ℝ} {L : ℝ → Point d → Point d}

/-- The first variation of a compact test is supported on its original
support. There is no bound on the later translates. -/
theorem exists_tangent
    (hform : ∀ t f x, g.test t f x = a t * f (L t x))
    (hfix : ∀ x, L 0 x = x)
    (hL : ContDiff ℝ ∞ (fun p : ℝ × Point d => L p.1 p.2))
    (ha : ContDiff ℝ ∞ a)
    {f : GNS.Letter d} (hf : HasCompactSupport (f : Point d → ℝ)) :
    ∃ b : GNS.Letter d, HasCompactSupport (b : Point d → ℝ) ∧
      ∀ t x, HasDerivAt (fun s => g.test s f x) (g.test t b x) t := by
  let F := fun p : ℝ × Point d => g.test p.1 f p.2
  have hF : ContDiff ℝ ∞ F := by
    simp only [F, hform]
    exact (ha.comp contDiff_fst).mul (f.smooth'.comp hL)
  let B := fun x : Point d => fderiv ℝ F (0,x) (1,0)
  have hB : ContDiff ℝ ∞ B :=
    ((hF.fderiv_right (m := ∞) (by simp)).comp
      (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const
  have hd (x : Point d) : HasDerivAt (fun t => g.test t f x) (B x) 0 := by
    change HasDerivAt (fun t => F (t,x)) (fderiv ℝ F (0,x) (1,0)) 0
    exact (hF.differentiable (by simp) (0,x)).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x))
  have hb : HasCompactSupport B := by
    refine hf.mono' ?_
    intro x hx
    by_contra hn
    have ht : Tendsto (fun t => L t x) (𝓝 0) (𝓝 x) :=
      (hL.continuous.comp (continuous_id.prodMk continuous_const)).tendsto' 0 x (hfix x)
    have he : (fun t => g.test t f x) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [ht.eventually ((isClosed_tsupport f).isOpen_compl.eventually_mem hn)]
        with t ht
      rw [hform, image_eq_zero_of_notMem_tsupport ht, mul_zero]
    exact hx ((hd x).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq he))
  refine ⟨hb.toSchwartzMap hB, hb, fun t x => ?_⟩
  rw [hform, hasDerivAt_iff_tendsto_slope_zero]
  have hv := (hasDerivAt_iff_tendsto_slope_zero.mp (hd (L t x))).const_mul (a t)
  refine hv.congr fun s => ?_
  simp only [zero_add, g.add, Function.comp_apply, g.zero, id_eq, hform t, smul_eq_mul]
  ring

/-- Smooth geometric motions act differentiably on compact field states.
The group law removes any need for uniform derivative estimates in time. -/
theorem one_mem_generatorDomain
    (hform : ∀ t f x, g.test t f x = a t * f (L t x))
    (hfix : ∀ x, L 0 x = x)
    (hL : ContDiff ℝ ∞ (fun p : ℝ × Point d => L p.1 p.2))
    (ha : ContDiff ℝ ∞ a)
    (hc : ∀ q, Tendsto (fun t => g.test t q) (𝓝 0) (𝓝 q))
    (h : g.LeftContinuous)
    {f : GNS.Letter d} (hf : HasCompactSupport (f : Point d → ℝ)) :
    GNS.one R f ∈ (g.group h).generatorDomain := by
  obtain ⟨b, _, hd⟩ := g.exists_tangent hform hfix hL ha hf
  have hF : ContDiff ℝ ∞ (fun p : ℝ × Point d => g.test p.1 f p.2) := by
    simp only [hform]
    exact (ha.comp contDiff_fst).mul (f.smooth'.comp hL)
  have hb : ContinuousAt (fun t => g.test t b) 0 := by
    simpa only [ContinuousAt, g.zero, id_eq] using hc b
  have ht := GNS.tendsto_parameter_quotient (u := fun t => g.test t f)
    (v := fun t => g.test t b) hF hd hb
  have hh := ((GNS.insertion R []).continuous.tendsto _).comp ht
  apply Domain.mem_generatorDomain_of_hasDerivAt _ (v := GNS.one R b)
  change HasDerivAt (fun t => g.action t (GNS.one R f)) _ _
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simpa only [Function.comp_def, map_sub, map_smul, GNS.insertion_apply, g.zero, id_eq,
    zero_add, GNS.one, g.action_vector, List.map_cons, List.map_nil] using hh

end UniqueCFT.Diamond.WordFlow
end
