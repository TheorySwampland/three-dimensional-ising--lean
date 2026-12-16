module

public import UniqueCFT.Selection.Loop.Repair.Mean
public import UniqueCFT.Selection.Loop.Splice.Domination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Dominated convergence at each fixed aperture. A uniform bound
is only needed after the first subsequence extraction. The small
estimate may have a later threshold at each individual radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop.Lower

open MeasureTheory Set Filter Real UniqueCFT.Geometry Entropy Sweep AngularProbe
open scoped Classical ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : AngularProfile} {Q : AngularProbe P Ω}
    {S : Finset Site → ℝ} {M D ε : ℝ} {t : ℕ → ℝ} {i : ℕ} {a : RepairAperture P}

def factor (Q : AngularProbe P Ω) (D : ℝ) := D * 32 * ((testLaw Q).real univ + 1)

def Bounded (S : Finset Site → ℝ) (a : RepairAperture P) (i : ℕ) (t : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ n in atTop, ∀ β ∈ Icc (P.scale i/4) (P.scale i), ∀ T ∈ Icc (4:ℝ) 8,
    slice S (exp (t n)) (a.angle i) β T ≤ ENNReal.ofReal C

def Small (S : Finset Site → ℝ) (a : RepairAperture P) (i : ℕ) (t : ℕ → ℝ) (ε : ℝ) : Prop :=
  ∀ β ∈ Icc (P.scale i/4) (P.scale i), ∀ T ∈ Icc (4:ℝ) 8, ∀ᶠ n in atTop,
    slice S (exp (t n)) (a.angle i) β T ≤ ENNReal.ofReal ε

def Uniform (S : Finset Site → ℝ) (a : RepairAperture P) (i : ℕ) (t : ℕ → ℝ) (ε : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ β ∈ Icc (P.scale i/4) (P.scale i), ∀ T ∈ Icc (4:ℝ) 8,
    slice S (exp (t n)) (a.angle i) β T ≤ ENNReal.ofReal ε

theorem Uniform.both (h : Uniform S a i t ε) : Bounded S a i t ∧ Small S a i t ε :=
  ⟨⟨ε,h⟩,fun β hb T hT => h.mono (fun _ hn => hn β hb T hT)⟩

theorem test_bound (h : LoopData P S M) (hQ : Q.Tight) (hD : 0 ≤ D) (hd : Splice.Density Q D)
    (hδ : ∀ ω, 1-cos (3*Splice.angle Q i ω) ∈ Icc 0 (1/10000)) (he : 0 < ε)
    (hu : Bounded S a i t) (hl : Small S a i t ε) :
    ∀ᶠ n in atTop, (∫ z, Q.lowerPrice h a t (i,n) z ∂Q.law t (i,n)) ≤ factor Q D * ε := by
  obtain ⟨C,hC⟩ := hu
  let F := fun n => average Q S a i (t n)
  let G := fun n z => (F n z).toReal
  have hm (n) : Measurable (G n) := (average_measurable h.entropy.site Q a i (t n)).ennreal_toReal
  have hp (n z) : 0 ≤ G n z := ENNReal.toReal_nonneg
  have h₁ : ∀ᶠ n in atTop, ∀ᵐ p ∂testLaw Q, F n p ≤ ENNReal.ofReal C := by
    filter_upwards [hC] with n hn
    exact (testLaw_range Q).mono fun p ht => hn _ (Splice.angle_range Q i p.2) _ ht
  have h₂ : ∀ᶠ n in atTop, ∀ᵐ p ∂testLaw Q, G n p ≤ (ENNReal.ofReal C).toReal :=
    h₁.mono fun _ hn => hn.mono fun _ hz => ENNReal.toReal_mono ENNReal.ofReal_ne_top hz
  have h₃ : ∀ᵐ p ∂testLaw Q, ∀ᶠ n in atTop, G n p ≤ ε := by
    filter_upwards [testLaw_range Q] with p ht
    filter_upwards [hl _ (Splice.angle_range Q i p.2) _ ht] with n hn
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hn).trans_eq (ENNReal.toReal_ofReal he.le)
  filter_upwards [h₁,Splice.eventual_integral hm hp h₂ he.le h₃ he] with n hn hi
  have hav : (∫⁻ p, F n p ∂testLaw Q) = ENNReal.ofReal (∫ p, G n p ∂testLaw Q) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi.1 (.of_forall (hp n))]
    exact lintegral_congr_ae (hn.mono fun _ hx =>
      (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx)).symm)
  have := Q.probability
  have : IsProbabilityMeasure (Q.law t (i,n)) := Q.physical.probability _ _
  have hmean := mean_le h hQ hd a t (i,n) hδ
  change (∫⁻ z, ENNReal.ofReal (Q.lowerPrice h a t (i,n) z) ∂Q.law t (i,n)) ≤
    ENNReal.ofReal D * (32 * ∫⁻ p, F n p ∂testLaw Q) at hmean
  rw [← ofReal_integral_eq_lintegral_ofReal (price_observed Q h a t (i,n)).integrable
    (.of_forall (price_nonneg Q h a t (i,n))),hav,← show ENNReal.ofReal 32 = 32 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 32),← ENNReal.ofReal_mul hD] at hmean
  have hpos : 0 ≤ ∫ p, G n p ∂testLaw Q := integral_nonneg (hp n)
  exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmean).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi.2 (by norm_num : (0:ℝ) ≤ 32))
      hD).trans_eq (by unfold factor; ring))

theorem vanishing_subsequence (h : LoopData P S M) (hQ : Q.Tight)
    (hs : ∀ ε > (0:ℝ), ∀ᶠ i in atTop, ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, Bounded S a i (t ∘ φ ∘ ψ) ∧ Small S a i (t ∘ φ ∘ ψ) ε) :
    VanishingMajorant iteratedTail (Q.law t) (Q.lowerPrice h a t) := by
  have := Q.probability
  have hi (ij) : Integrable (Q.lowerPrice h a t ij) (Q.law t ij) := by
    have : IsProbabilityMeasure (Q.law t ij) := Q.physical.probability _ _
    exact (price_observed Q h a t ij).integrable
  refine ⟨_,⟨.of_forall hi,?_⟩,.of_forall fun _ => .of_forall fun _ => le_rfl⟩
  apply tendsto_order.mpr
  refine ⟨fun b hb => .of_forall fun ij =>
    hb.trans_le (integral_nonneg (price_nonneg Q h a t ij)),?_⟩
  intro c hc
  obtain ⟨D,hD,hd⟩ := Splice.density_exists hQ.localRadii
  have hw : Tendsto (fun ε : ℝ => factor Q D * ε) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [id_eq,mul_zero] using ht.const_mul (factor Q D)
  obtain ⟨ε,hε,hc'⟩ := ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε from self_mem_nhdsWithin).and
    (hw.eventually_lt_const hc)).exists
  apply eventually_curry_iff.mpr
  filter_upwards [hs ε hε,delta_small Q] with i hi hδ
  by_contra hh
  obtain ⟨φ,hφ,hf⟩ := extraction_of_frequently_atTop (not_eventually.mp hh)
  obtain ⟨ψ,hu,hl⟩ := hi φ hφ
  obtain ⟨n,hn⟩ := (test_bound h hQ hD hd hδ hε hu hl).exists
  exact hf (ψ n) (hn.trans_lt hc')

end UniqueCFT.Selection.Loop.Lower
end
