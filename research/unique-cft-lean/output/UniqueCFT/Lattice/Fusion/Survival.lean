module

public import NonGaussianQFT.Current.Survival
public import NonGaussianQFT.Current.Ratio

/-!
# Domination of a two-terminal avoidance probability

Enlarge an induced graph by its two terminals. A disclosed set meeting
either terminal contributes zero. On every other disclosed set, the
partition-function ratio is largest before the enlargement. This permits
comparison with ordinary sourced currents without estimating a tail
probability on graphs with arbitrary terminal couplings.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (g : Graph V E) {D B W U : Finset V} {a b : V}

theorem vacancy_le (hU : U ⊆ B) (hB : B ⊆ D) :
    g.vacancy D W U ≤ g.vacancy B W U :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (div_nonneg (g.Z_pos _).le (g.Z_pos _).le) (g.Z_sdiff_ratio_antitone hU hB) 2)
    (g.markBlock_nonneg _ _)

theorem survival_terminal (hB : B ⊆ D) (hab : ∀ x ∈ D, x ∉ B → x = a ∨ x = b) :
    g.survival D W a b =
      ∑ U ∈ B.powerset with W ⊆ U, g.vacancy D W U * g.corrIn (D \ U) a b := by
  refine (Finset.sum_subset (Finset.filter_subset_filter _ (Finset.powerset_mono.mpr hB)) ?_).symm
  intro U hU hu
  obtain ⟨hs, hw⟩ := Finset.mem_filter.mp hU
  have hh : ¬U ⊆ B := fun h => hu (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h, hw⟩)
  obtain ⟨x, hx, hn⟩ := Finset.not_subset.mp hh
  have he : ¬(a ∈ D \ U ∧ b ∈ D \ U) := by
    intro h
    rcases hab x (Finset.mem_powerset.mp hs hx) hn with rfl | rfl
    · exact (Finset.mem_sdiff.mp h.1).2 hx
    · exact (Finset.mem_sdiff.mp h.2).2 hx
  rw [Graph.corrIn, ite_eq_right he, mul_zero]

variable {ι : Type*} (I : Finset ι) (x y : ι → V) (w : ι → ℝ)

theorem survival_le_sum (hB : B ⊆ D) (hab : ∀ v ∈ D, v ∉ B → v = a ∨ v = b)
    (hw : ∀ i ∈ I, 0 ≤ w i)
    (hc : ∀ U ⊆ B, g.corrIn (D \ U) a b ≤
      ∑ i ∈ I, w i * g.corrIn (B \ U) (x i) (y i)) (W : Finset V) :
    g.survival D W a b ≤ ∑ i ∈ I, w i * g.survival B W (x i) (y i) := by
  rw [survival_terminal g hB hab]
  simp only [Graph.survival, Finset.mul_sum]
  rw [Finset.sum_comm (s := I)]
  refine Finset.sum_le_sum fun U hU => ?_
  have hu := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
  apply (mul_le_mul_of_nonneg_left (hc U hu) (g.vacancy_nonneg _ _ _)).trans
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [mul_left_comm (w i)]
  exact mul_le_mul_of_nonneg_right (vacancy_le g hu hB)
    (mul_nonneg (hw i hi) (g.corrIn_nonneg _ _ _))

theorem avoid_le_sum (hB : B ⊆ D) (hab : ∀ v ∈ D, v ∉ B → v = a ∨ v = b)
    (hw : ∀ i ∈ I, 0 ≤ w i)
    (hc : ∀ U ⊆ B, g.corrIn (D \ U) a b ≤
      ∑ i ∈ I, w i * g.corrIn (B \ U) (x i) (y i)) (hW : W ⊆ B) :
    g.sourced D a b (fun K => if Disjoint K W then 1 else 0) ≤
      ∑ i ∈ I, w i * g.sourced B (x i) (y i) (fun K => if Disjoint K W then 1 else 0) := by
  simpa only [g.survival_eq_sourced (hW.trans hB), g.survival_eq_sourced hW] using
    survival_le_sum g I x y w hB hab hw hc W

end UniqueCFT.Fusion

end
