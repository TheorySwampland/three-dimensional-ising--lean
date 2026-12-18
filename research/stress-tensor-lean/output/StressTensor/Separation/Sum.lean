module

public import StressTensor.Separation.Rule
import Mathlib.Analysis.Analytic.Constructions

/-! The local equations are linear in the matrix element. Finite sums
can therefore account for all spectator orbits without changing the
spectral set in the second collision. -/

@[expose] public section
noncomputable section
namespace StressTensor.Separation

open Filter QFTInfra.Foundation
open scoped Topology

variable {ι : Type*} [Fintype ι] {Δ τ : ℝ} {s : ℕ → Finset ℝ}
    {E : ι → MatrixElement} {D : Set (Point 2)}

theorem Extends.sum {f : ι → Point 2 → ℂ} (h : ∀ i, Extends D (f i)) :
    Extends D (fun x => ∑ i, f i x) := by
  choose S hs hd ha using h
  refine ⟨⋃ i, S i, Set.finite_iUnion hs, ?_, ?_⟩
  · exact fun x hx hmem => by
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hmem
      exact hd i hx hi
  intro x hx
  exact Finset.analyticAt_fun_sum _ (fun i _ => ha i x
    (fun hi => hx (Set.mem_iUnion.mpr ⟨i,hi⟩)))

theorem C_sum (E : ι → MatrixElement) (a : Fin 4) (x y : Point 2) :
    C (fun v => ∑ i, E i v) a x y = fun v => ∑ i, C (E i) a x y v := by
  funext v
  exact Finset.sum_comm

theorem single_sum (E : ι → MatrixElement) (a : Fin 4) (z : Point 2) :
    single (fun v => ∑ i, E i v) a z = fun x => ∑ i, single (E i) a z x := by
  funext x
  simp only [single,C_sum,Complex.ofReal_sum]

theorem double_sum (E : ι → MatrixElement) (a b : Fin 4) (z w : Point 2) (t : ℝ) :
    double (fun v => ∑ i, E i v) a b z w t =
      fun u v => ∑ i, double (E i) a b z w t u v := by
  funext u v
  simp only [double,U,Complex.ofReal_sum]
  exact Finset.sum_comm

theorem contact_sum (E : ι → MatrixElement) (x z y : Point 2) (r : ℝ) :
    contact (fun v => ∑ i, E i v) x z y r = ∑ i, contact (E i) x z y r := by
  simp only [contact,C_sum]

theorem Rule.sum (h : ∀ i, Rule Δ τ s (E i) D) : Rule Δ τ s (fun v => ∑ i, E i v) D := by
  constructor
  · exact fun {_ _} hp => Finset.sum_congr rfl fun i _ => (h i).symmetric hp
  · intro a ha z hz
    rw [single_sum]
    exact Extends.sum fun i => (h i).analytic a ha z hz
  · intro a b ha hb hab z hz w
    filter_upwards [eventually_all.mpr (fun i => (h i).expansion a b ha hb hab z hz w)]
      with t ht
    simp_rw [double_sum,single_sum,Finset.mul_sum]
    exact Expansion.sum ht
  · intro x hx y hy hne z hz
    simp_rw [contact_sum,C_sum,Finset.mul_sum]
    exact tendsto_finsetSum _ (fun i _ => (h i).fusion x hx y hy hne z hz)

end StressTensor.Separation
end
