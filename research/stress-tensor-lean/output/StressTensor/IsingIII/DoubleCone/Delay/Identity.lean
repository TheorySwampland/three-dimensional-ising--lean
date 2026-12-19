module

public import StressTensor.IsingIII.DoubleCone.Delay.Line
public import StressTensor.IsingIII.DoubleCone.Patch.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral

/-! The identity theorem along a single complex time parameter suffices
for all simultaneous coordinate displacements. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Delay

open Matrix Filter Set QFTInfra.Foundation QFTInfra.Foundation.Minkowski
open UniqueCFT.Diamond (time)
open UniqueCFT.Diamond.Domain (vertical vertical_im)
open StressTensor.IsingIII.RealTime
open StressTensor.IsingIII.RealTime.Tube
open ComplexChart
open scoped Topology ContDiff

variable {n : ℕ} {K : Set (Point 2)} {c : Fin n → ℝ}

open Boundary (Param Regular box)
variable {X : Config 2 n} {S : Set (Config 2 n)} {b : ℝ}

theorem wick_time (x : Point 2) : (imagPart (wick x)) 0 = x 0 := by
  simp [imagPart, wick]

theorem ordered_wick {X : Config 2 n} (hx : wick ∘ X ∈ forwardTube n) :
    OPE.Buffered.Magnetic.Ordered X := by
  constructor
  · intro i
    have ht : 0 < imagPart (wick (X i)) 0 := (hx.2 i).1
    rwa [wick_time] at ht
  · cases n with
    | zero => intro i; exact i.elim0
    | succ n =>
      refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
      have hp : 0 < imagPart (wick (X i.succ) - wick (X i.castSucc)) 0 :=
        (hx.1 i.castSucc (by simp)).1
      change 0 < imagPart (wick (X i.succ)) 0 - imagPart (wick (X i.castSucc)) 0 at hp
      rwa [wick_time, wick_time, sub_pos] at hp

theorem mapPoints_wick (X : Config 2 n) : mapPoints (wick ∘ X) = wick ∘ (h ∘ X) :=
  funext fun i => gC_wick (X i)

theorem wick_patch {X : Config 2 n} (hx : wick ∘ X ∈ domain n) : X ∈ patch n :=
  ⟨ordered_wick hx.1, ordered_wick (by rw [← mapPoints_wick]; exact hx.2.2)⟩

theorem line_holomorphic (c : Fin n → ℝ) (e : ℝ) (X : Config 2 n) :
    Differentiable ℂ (timeLine c e X) := by
  refine differentiable_pi.mpr fun i => differentiable_pi.mpr fun j => ?_
  fin_cases j <;> simp [timeLine]

private theorem imag_tendsto :
    Tendsto (fun t : ℝ => (t : ℂ) * Complex.I) (𝓝[>] 0) (𝓝[≠] 0) := by
  have ht : Tendsto (fun t : ℝ => (t : ℂ) * Complex.I) (𝓝 0) (𝓝 0) := by
    have he : Continuous (fun t : ℝ => (t : ℂ) * Complex.I) :=
      Complex.continuous_ofReal.mul continuous_const
    simpa using he.tendsto 0
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (ht.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (show 0 < t from ht').ne') Complex.I_ne_zero

variable {G H : ComplexConfig 2 n → ℂ}

/-- Equality on the ordered Euclidean slice propagates along the real
time contraction. No holomorphic continuation at a real boundary point
is used. -/
theorem Safe.continue_eq (hc : Safe K c b) (hk : K ⊆ cone) (ht : Stable K)
    {e : ℝ} (he : e ∈ Ioc 0 b) (hx : X ∈ cube K n)
    (hG : DifferentiableOn ℂ G (domain n)) (hH : DifferentiableOn ℂ H (domain n))
    (hw : ∀ Y ∈ patch n, G (wick ∘ Y) = H (wick ∘ Y)) :
    G (verticalPoints c e X) = H (verticalPoints c e X) := by
  let l := timeLine c e X
  let I := Complex.ofReal '' Icc (0 : ℝ) 1
  let U := l ⁻¹' domain n
  have hline : Differentiable ℂ l := line_holomorphic c e X
  have hu : IsOpen U := (domain_open n).preimage hline.continuous
  have hi : I ⊆ U := by
    rintro _ ⟨r,hr,rfl⟩
    exact hc.line_domain hk ht he hx hr
  have hz : (0 : ℂ) ∈ I := ⟨0, ⟨le_rfl,zero_le_one⟩, Complex.ofReal_zero⟩
  have ha : (1 : ℂ) ∈ I := ⟨1, ⟨zero_le_one,le_rfl⟩, Complex.ofReal_one⟩
  have analy {f : ComplexConfig 2 n → ℂ} (hf : DifferentiableOn ℂ f (domain n)) :
      AnalyticOnNhd ℂ (f ∘ l) I := by
    intro z hZ
    exact (hf.comp hline.differentiableOn (show MapsTo l U (domain n) from fun _ h => h)).analyticAt
      (hu.mem_nhds (hi hZ))
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), (G ∘ l) z = (H ∘ l) z := by
    apply imag_tendsto.frequently
    apply Eventually.frequently
    filter_upwards [imag_tendsto.eventually
      (mem_nhdsWithin_of_mem_nhds (hu.mem_nhds (hi hz)))] with t hmem
    have hy : l ((t : ℂ) * Complex.I) ∈ domain n := hmem
    unfold l at hy ⊢
    simp only [Function.comp_apply, line_imag] at hy ⊢
    exact hw _ (wick_patch hy)
  have hI : IsPreconnected I :=
    isPreconnected_Icc.image Complex.ofReal Complex.continuous_ofReal.continuousOn
  have heq := (analy hG).eqOn_of_preconnected_of_frequently_eq (analy hH) hI hz hfreq ha
  have h1 : l 1 = verticalPoints c e X := by
    have hx' : contractTime 1 ∘ X = X := by
      funext i j
      fin_cases j <;> simp [contractTime]
    simpa only [Complex.ofReal_one, hx'] using line_real c e X 1
  simpa only [Function.comp_apply, h1] using heq

#check @wick_time
#print axioms wick_time
#check @ordered_wick
#print axioms ordered_wick
#check @mapPoints_wick
#print axioms mapPoints_wick
#check @wick_patch
#print axioms wick_patch
#check @line_holomorphic
#print axioms line_holomorphic
#check @Safe.continue_eq
#print axioms Safe.continue_eq

end StressTensor.IsingIII.DoubleCone.Delay
end
