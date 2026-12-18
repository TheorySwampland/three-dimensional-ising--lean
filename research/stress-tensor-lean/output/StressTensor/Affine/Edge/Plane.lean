module

public import QFTModel.Ising3D.Definition
public import UniqueCFT.Lattice.Sharp.Dose
import NonGaussianQFT.Mirror.MMS
import NonzeroQFT.AtlasUpperCubeGeometry

/-! A thin observation needs a two-dimensional row bound. Split at half
the physical radius and sum the perimeter gains for the axial two-point
power p < 2. Neither the planar position nor holes in the set matter. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Edge

open QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticeRadius spinCorrelation axialCorrelation mem_box_iff_latticeRadius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState
  (selectionMMS spinCorrelation_nonneg)
open UniqueCFT UniqueCFT.Overlap

variable {T : Finset Site} {d : Fin 3} {s : ℝ}

/-- A site set lies in a single coordinate plane, not necessarily one
passing through the origin. -/
def Planar (d : Fin 3) (T : Finset Site) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, i d = j d

theorem Planar.subset {U : Finset Site} (h : Planar d T) (hu : U ⊆ T) : Planar d U :=
  fun i hi j hj => h i (hu hi) j (hu hj)

theorem planar_card (ht : Planar d T) (o : Site) {n : ℕ} (hn : 1 ≤ n)
    (htn : ∀ i ∈ T, latticeRadius (i - o) ≤ n) : (T.card : ℝ) ≤ 9 * (n:ℝ)^2 := by
  let I := Finset.Icc (-(n:ℤ)) n
  have hI : I.card = 2 * n + 1 := by unfold I; rw [Int.card_Icc]; omega
  have hm (i : Site) (hi : i ∈ T) (j : Fin 3) : (i - o) j ∈ I := by
    have hb : i - o ∈ box n := mem_box_iff_latticeRadius_le.mpr (htn i hi)
    exact Fintype.mem_piFinset.mp hb j
  let g (i : Site) := ((i - o) (d.succAbove 0), (i - o) (d.succAbove 1))
  have hg : Set.InjOn g T := by
    intro i hi j hj he
    have h₁ : i (d.succAbove 0) = j (d.succAbove 0) :=
      sub_left_inj.mp (congrArg Prod.fst he)
    have h₂ : i (d.succAbove 1) = j (d.succAbove 1) :=
      sub_left_inj.mp (congrArg Prod.snd he)
    have h₃ := ht i hi j hj
    ext l
    fin_cases d <;> fin_cases l <;> first | exact h₁ | exact h₂ | exact h₃
  have hc : T.card ≤ (I ×ˢ I).card :=
    Finset.card_le_card_of_injOn g
      (fun i hi => Finset.mem_product.mpr ⟨hm i hi _, hm i hi _⟩) hg
  rw [Finset.card_product, hI, ← sq] at hc
  have hcast : (T.card : ℝ) ≤ (2 * (n:ℝ) + 1)^2 := by exact_mod_cast hc
  have hreal : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact hcast.trans ((pow_le_pow_left₀ (by positivity)
    (show 2 * (n:ℝ) + 1 ≤ 3 * n by linarith) 2).trans_eq (by ring))

theorem summation (p : ℝ) (hp : p < 2) (A B : ℝ) (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ A ≤ C ∧ B + C / (2:ℝ)^(2-p) ≤ C := by
  let r := (2:ℝ)^(2-p)
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) (sub_pos.mpr hp)
  have hpr : 0 < r := one_pos.trans hr
  let C := max A (B * r / (r-1))
  have hC : 0 < C := ha.trans_le (le_max_left _ _)
  have h : B * r ≤ C * (r-1) := (div_le_iff₀ (sub_pos.mpr hr)).mp (le_max_right _ _)
  refine ⟨C, hC, le_max_left _ _, ?_⟩
  change B + C / r ≤ C
  rw [← le_sub_iff_add_le', div_le_iff₀ hpr]
  linarith

theorem halve {n : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    ((↑(n/2 : ℕ) : ℝ)^r) ≤ (n:ℝ)^r / (2:ℝ)^r := by
  rw [← Real.div_rpow (by positivity) (by norm_num : (0:ℝ) ≤ 2)]
  refine Real.rpow_le_rpow (by positivity) ?_ hr
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact_mod_cast Nat.div_mul_le_self n 2

end StressTensor.Affine.Edge
end
