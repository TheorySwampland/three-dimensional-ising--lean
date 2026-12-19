module

public import StressTensor.IsingIII.QuarterTurn.Continuation
public import UniqueCFT.Conformal.Modular.Inclusion.Strip
import Mathlib.Analysis.Complex.PhragmenLindelof

/-! A criterion for imaginary rapidity by weak continuation on a total
test family. The strip has height π so its parameter is twice the
physical rapidity. A two-edge estimate extends the test identities
from a dense span without any assumed bound on graph norms. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.QuarterTurn.Core

open Complex Filter UniqueCFT
open UniqueCFT.Modular (motion low low_tendsto standard)
open UniqueCFT.Modular.Borchers (strip interior interior_open interior_le punctured_le)
open UniqueCFT.Modular.Inclusion (base_point top_point strip_unique_top)
open scoped Real Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : StandardSubspace H} {x y v w : H} {F G : ℂ → ℂ}

/-- A bounded scalar extension with prescribed lower and upper edges. -/
structure Edges (S : StandardSubspace H) (x y v : H) (F : ℂ → ℂ) : Prop where
  hol : DifferentiableOn ℂ F interior
  cont : ContinuousOn F strip
  bound : ∃ C : ℝ, ∀ z ∈ strip, ‖F z‖ ≤ C
  bottom : ∀ t : ℝ, F t = ⟪x, motion S (t / 2) v⟫_ℂ
  top : ∀ t : ℝ, F (t + π * I) = ⟪y, motion S (t / 2) v⟫_ℂ

def Admits (S : StandardSubspace H) (x y v : H) : Prop := ∃ F, Edges S x y v F

theorem Edges.add (hf : Edges S x y v F) (hg : Edges S x y w G) :
    Edges S x y (v + w) (F + G) where
  hol := hf.hol.add hg.hol
  cont := hf.cont.add hg.cont
  bound := by
    obtain ⟨A,hA⟩ := hf.bound
    obtain ⟨B,hB⟩ := hg.bound
    exact ⟨A + B, fun z hz => (norm_add_le _ _).trans (add_le_add (hA z hz) (hB z hz))⟩
  bottom t := by rw [Pi.add_apply, hf.bottom, hg.bottom, map_add, inner_add_right]
  top t := by rw [Pi.add_apply, hf.top, hg.top, map_add, inner_add_right]

theorem Edges.smul (hf : Edges S x y v F) (c : ℂ) :
    Edges S x y (c • v) (fun z => c * F z) where
  hol := (differentiableOn_const _).mul hf.hol
  cont := continuousOn_const.mul hf.cont
  bound := by
    obtain ⟨A,hA⟩ := hf.bound
    exact ⟨‖c‖ * A, fun z hz => (norm_mul c (F z)).trans_le
      (mul_le_mul_of_nonneg_left (hA z hz) (norm_nonneg _))⟩
  bottom t := by rw [hf.bottom, map_smul, inner_smul_right]
  top t := by rw [hf.top, map_smul, inner_smul_right]

theorem Edges.estimate (hf : Edges S x y v F) {z : ℂ} (hz : z ∈ strip) :
    ‖F z‖ ≤ max ‖x‖ ‖y‖ * ‖v‖ := by
  have hcl : closure interior ⊆ strip := by
    have hc : IsClosed strip := (isClosed_le continuous_const continuous_im).inter
      (isClosed_le continuous_im continuous_const)
    exact closure_minimal (interior_le.trans punctured_le) hc
  have hd : DiffContOnCl ℂ F interior := ⟨hf.hol, hf.cont.mono hcl⟩
  apply PhragmenLindelof.horizontal_strip hd _ _ _ hz.1 hz.2
  · obtain ⟨B,hB⟩ := hf.bound
    refine ⟨0, by rw [sub_zero, div_self Real.pi_ne_zero]; exact zero_lt_one,
      0, Asymptotics.IsBigO.of_bound B ?_⟩
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with u hu
    rw [zero_mul, Real.exp_zero, norm_one, mul_one]
    exact hB u ⟨hu.1.le, hu.2.le⟩
  · intro u hu
    have he := re_add_im u
    rw [hu, ofReal_zero, zero_mul, add_zero] at he
    rw [← he, hf.bottom]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul (le_max_left _ _) (LinearIsometry.norm_map _ _).le (norm_nonneg _)
        ((norm_nonneg _).trans (le_max_left _ _)))
  · intro u hu
    have he := re_add_im u
    rw [hu] at he
    rw [← he, hf.top]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul (le_max_right _ _) (LinearIsometry.norm_map _ _).le (norm_nonneg _)
        ((norm_nonneg _).trans (le_max_right _ _)))

theorem Edges.dist_le (hf : Edges S x y v F) (hg : Edges S x y w G) {z : ℂ} (hz : z ∈ strip) :
    dist (F z) (G z) ≤ max ‖x‖ ‖y‖ * dist v w := by
  simpa only [Pi.add_apply, neg_one_smul, neg_one_mul, ← sub_eq_add_neg, dist_eq_norm] using
    (hf.add (hg.smul (-1))).estimate hz

/-- Convergence of test inputs implies uniform convergence on both
edges and hence on the full closed strip. -/
theorem admits_closed (S : StandardSubspace H) (x y : H) :
    IsClosed {v | Admits S x y v} := by
  apply IsSeqClosed.isClosed
  intro u a hu ha
  choose f hf using (show ∀ n, ∃ F, Edges S x y (u n) F from hu)
  have hc : UniformCauchySeqOn f atTop strip := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    let C := max ‖x‖ ‖y‖
    have hC : 0 < C + 1 := add_pos_of_nonneg_of_pos
      ((norm_nonneg _).trans (le_max_left _ _)) zero_lt_one
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ha.cauchySeq _ (div_pos hε hC)
    refine ⟨N, fun m hm n hn z hz => ?_⟩
    exact ((hf m).dist_le (hf n) hz).trans_lt
      ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg).trans_lt
        ((lt_div_iff₀' hC).mp (hN m hm n hn)))
  let g (z : ℂ) := limUnder atTop fun n => f n z
  have ht (z : ℂ) (hz : z ∈ strip) : Tendsto (fun n => f n z) atTop (𝓝 (g z)) :=
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hc.cauchySeq hz))
  have hg := hc.tendstoUniformlyOn_of_tendsto ht
  refine ⟨g, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hg.mono (interior_le.trans punctured_le)).tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun n => (hf n).hol) interior_open
  · exact hg.continuousOn (Frequently.of_forall fun n => (hf n).cont)
  · exact ⟨max ‖x‖ ‖y‖ * ‖a‖, fun z hz => le_of_tendsto_of_tendsto'
      (ht z hz).norm (tendsto_const_nhds.mul ha.norm) fun n => (hf n).estimate hz⟩
  · intro t
    have h := ((motion S (t / 2)).continuous.tendsto _).comp ha
    exact tendsto_nhds_unique (ht _ (base_point t))
      (((tendsto_const_nhds (x := x)).inner (𝕜 := ℂ) h).congr fun n => ((hf n).bottom t).symm)
  · intro t
    have h := ((motion S (t / 2)).continuous.tendsto _).comp ha
    exact tendsto_nhds_unique (ht _ (top_point t))
      (((tendsto_const_nhds (x := y)).inner (𝕜 := ℂ) h).congr fun n => ((hf n).top t).symm)

theorem admits_of_total {ι : Type*} {v : ι → H} (hv : GNS.Spectrum.Wick.Total v)
    (ha : ∀ i, Admits S x y (v i)) (u : H) : Admits S x y u := by
  refine hv.induction (P := Admits S x y) (admits_closed S x y) ha ?_ ?_ ?_ u
  · exact ⟨fun _ => 0, differentiableOn_const _, continuousOn_const,
      ⟨0, fun _ _ => (norm_zero).le⟩, fun _ => by rw [map_zero, inner_zero_right],
      fun _ => by rw [map_zero, inner_zero_right]⟩
  · rintro _ _ ⟨_,hf⟩ ⟨_,hg⟩
    exact ⟨_, hf.add hg⟩
  · rintro c _ ⟨_,hf⟩
    exact ⟨_, hf.smul c⟩

end StressTensor.IsingIII.QuarterTurn.Core
end
