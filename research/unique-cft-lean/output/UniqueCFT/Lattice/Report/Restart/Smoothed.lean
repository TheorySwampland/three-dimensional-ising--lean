module

public import UniqueCFT.Lattice.Report.Restart.Trim
public import UniqueCFT.Lattice.Report.Lift.Test
import Mathlib.Tactic.Linarith

/-! Replace the finite screening rule by a tame rule within half
of its original stability budget, before choosing the calibration
probe. Appending shared private bits preserves this distance. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Restart

open Filter MeasureTheory QFTModel.Ising3D Response
open Annulus (core)
open Entropy (Pattern)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest}
    {A B : Type} [Fintype A] [Fintype B] {φ : A → A} {r m a ε D V : ℝ}
    {F G : Sensor A}

theorem pair_distance (p q : Law A) (s : Law B) :
    (p.pair s).distance (q.pair s) = p.distance q := by
  rw [Law.distance,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ j, |p.mass i * s.mass j - q.mass i * s.mass j|) = _
  simp only [← sub_mul,abs_mul,fun j => abs_of_pos (s.positive j),← Finset.mul_sum,s.total,mul_one]

def Near (ν : CriticalState) (p : NormalizationTest) (r a D : ℝ) (F G : Sensor A) : Prop :=
  G.Supported ν p a (core r a) ∧
    (microscopic ν (core r a)).mean (fun x =>
      (F.rule ν p a (core r a) x).distance (G.rule ν p a (core r a) x)) ≤ D

theorem Near.together {H : Sensor B} (h : Near ν p r a D F G)
    (hs : H.Supported ν p a (core r a)) : Near ν p r a D (F.together H) (G.together H) := by
  refine ⟨fun σ τ he => congrArg₂ Law.pair (h.1 σ τ he) (hs σ τ he),?_⟩
  simpa only [Sensor.rule,Sensor.together,pair_distance] using h.2

theorem Near.stable (h : Near ν p r a (D/2) F G) (hf : StableAt ν p r V ε D a F) :
    StableAt ν p r V ε (D/2) a G := by
  refine ⟨h.1,fun S hS => hf.2 S ?_⟩
  apply le_trans (Law.mean_mono (microscopic ν (core r a)) (fun x =>
    Law.distance_triangle _ (G.rule ν p a (core r a) x) (S x)))
  rw [Law.mean_add]
  exact (add_le_add h.2 hS).trans_eq (add_halves D)

private theorem distance_bound (p q : Law A) : |p.distance q| ≤ 2 := by
  rw [Law.distance,abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
  apply (Finset.sum_le_sum fun i _ => abs_sub (p.mass i) (q.mass i)).trans
  simp only [fun i => abs_of_pos (p.positive i), fun i => abs_of_pos (q.positive i),
    Finset.sum_add_distrib,p.total,q.total]
  norm_num

theorem exists_tame_near (ν : CriticalState) (p : NormalizationTest)
    (hr : 0 < r) (hd : 0 < D) (hφ : Function.Involutive φ) (hreg : F.Regular r m)
    (hflip : ∀ X b, (F.read (-X)).mass (φ b) = (F.read X).mass b) :
    ∃ G : Sensor A, G.Regular r m ∧ TameSensor G ∧
      (∀ X b, (G.read (-X)).mass (φ b) = (G.read X).mass b) ∧
      ∀ᶠ a in 𝓝[>] (0 : ℝ), F.Supported ν p a (core r a) → Near ν p r a D F G := by
  obtain ⟨Q,hQ⟩ := Formula.exists_of_regular hφ hreg hflip
  let J := fun (X : TemperedField) δ => (F.read X).distance (pre Q δ X)
  have hc : Continuous (Function.uncurry J) := by
    exact continuous_finsetSum _ fun b _ => ((F.continuous b).comp continuous_fst
      |>.sub (pre_continuous Q b)).abs
  have hz (X : TemperedField) : J X 0 = 0 := by
    unfold J
    rw [← hQ]
    have he : pre Q 0 X = Q.sensor.read X := by simp [pre,trim,Formula.sensor,Sensor.windows]
    simp [he,Law.distance]
  obtain ⟨δ,hδ,ht⟩ := Lift.eventually_integral_small ν p hc (fun _ _ => distance_bound _ _) hz hd
  refine ⟨preprocess Q δ,preprocess_regular Q hδ,preprocess_tame Q hδ,
    preprocess_flip Q δ,?_⟩
  filter_upwards [self_mem_nhdsWithin,ht] with t h₁ h₂ hs
  have hw := preprocess_supported Q δ ν p hr h₁
  refine ⟨hw,?_⟩
  rw [micro_mean]
  exact le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun σ =>
    congrArg₂ Law.distance (F.rule_eq ν p hs σ) ((preprocess Q δ).rule_eq ν p hw σ)))) h₂

end UniqueCFT.Report.Restart
end
