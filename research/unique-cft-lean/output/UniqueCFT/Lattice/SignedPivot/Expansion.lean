module

public import UniqueCFT.Lattice.SignedPivot.Pull
public import UniqueCFT.Lattice.SignedPivot.Witness
public import UniqueCFT.Lattice.Transfer.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A fixed product expansion of the limiting density is evaluated on
the actual lattice. Both error and coefficient bounds hold for the same
finite list at every sufficiently fine index. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.SignedPivot

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Coupling Mixing
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
open Report.Collar UniqueCFT.Transfer Entropy.Kosaki

variable {n : ℕ → ℕ} {x y z : ℝ}

variable {δ : ℝ}

structure Expansion (w : Realization ν p a μ) (n : ℕ → ℕ) (δ : ℝ) where
  m : ℕ
  c : Fin m → ℝ
  f : Fin m → RealTest
  g : Fin m → RealTest
  X : ℕ → Fin m → Lp ℝ 2 (law μ)
  Y : ℕ → Fin m → Lp ℝ 2 (law μ)
  K : ℝ
  positive : 0 < K
  first : ∀ i, WindowTest (1/2) 1 (f i)
  second : ∀ i, WindowTest 2 3 (g i)
  x : ∀ j i, X j i =ᵐ[law μ] fun ω => Real.exp (w.field j ω (f i))
  y : ∀ j i, Y j i =ᵐ[law μ] fun ω => Real.exp (w.field j ω (g i))
  estimate : ∀ᶠ j in atTop,
    dist (exactVector w j (inner (n j)) (outer (n j))) (basis c (X j) (Y j)) ≤ δ ∧
      (∀ i, |c i| * ‖X j i‖ ≤ K) ∧ ∀ i, |c i| * ‖Y j i‖ ≤ K

theorem realize_exp (w : Realization ν p a μ) {u : Lp ℝ 2 μ.toMeasure}
    (hu : u ∈ expVectors μ (band x y)) :
    ∃ (f : RealTest) (X : ℕ → Lp ℝ 2 (law μ)), WindowTest x y f ∧
      (∀ j, X j =ᵐ[law μ] fun ω => Real.exp (w.field j ω f)) ∧
      Tendsto X atTop (𝓝 (bulkMap μ u)) := by
  obtain ⟨f,hf,he⟩ := hu
  obtain ⟨X,v,hX,hv,ht⟩ := w.exp_limit f hf.1
  have hv' : v = u := Lp.ext (hv.trans he.symm)
  exact ⟨f,X,hf,hX,hv' ▸ ht⟩

lemma bounded_family {m : ℕ} (c : Fin m → ℝ)
    {X : Fin m → ℕ → Lp ℝ 2 (law μ)} {u : Fin m → Lp ℝ 2 (law μ)}
    (h : ∀ i, Tendsto (X i) atTop (𝓝 (u i))) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop, ∀ i, |c i| * ‖X i j‖ ≤ K := by
  let B i := |c i| * ‖u i‖
  have hb (i) : 0 ≤ B i := mul_nonneg (abs_nonneg _) (norm_nonneg _)
  refine ⟨(∑ i, B i) + 1, add_pos_of_nonneg_of_pos (Finset.sum_nonneg
    (fun i _ => hb i)) zero_lt_one, eventually_all.mpr ?_⟩
  intro i
  exact ((h i).norm.const_mul |c i|).eventually_le_const
    ((Finset.single_le_sum (f := B) (fun i _ => hb i) (Finset.mem_univ i)).trans_lt
      (lt_add_one _))

theorem expansion_exists (w : Realization ν p a μ) (hu : Physical a n 1) (hd : 0 < δ) :
    Nonempty (Expansion w n δ) := by
  obtain ⟨m, c, u, v, hu', hv', he⟩ := approximating_products w hu (half_pos hd)
  choose f X hf hx ht using fun i => realize_exp w (hu' i)
  choose g Y hg hy ht' using fun i => realize_exp w (hv' i)
  obtain ⟨A,ha,hA⟩ := bounded_family c ht
  obtain ⟨B,_,hB⟩ := bounded_family c ht'
  let L := ∑ i, c i • productVector (bulkMap μ (u i)) (bulkMap μ (v i))
  have hprod : Tendsto (fun j => ∑ i, c i • productVector (X i j) (Y i j)) atTop (𝓝 L) :=
    tendsto_finsetSum _ fun i _ => (productVector_tendsto (ht i) (ht' i)).const_smul (c i)
  refine ⟨m, c, f, g, fun j i => X i j, fun j i => Y i j, max A B,
    ha.trans_le (le_max_left _ _), hf, hg, fun j i => hx i j, fun j i => hy i j, ?_⟩
  filter_upwards [he, hA, hB, Metric.tendsto_nhds.mp hprod _ (half_pos hd)]
    with j h₁ h₂ h₃ h₄
  refine ⟨?_, fun i => (h₂ i).trans (le_max_left _ _), fun i => (h₃ i).trans (le_max_right _ _)⟩
  exact (dist_triangle_right _ _ L).trans ((add_le_add h₁.le h₄.le).trans_eq (add_halves δ))

end UniqueCFT.SignedPivot
end
