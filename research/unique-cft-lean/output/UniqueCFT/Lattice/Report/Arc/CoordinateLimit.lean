module

public import UniqueCFT.Lattice.Report.Null.Coefficient
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Algebra-valued convergence checked in real coordinates. Product
and sum limits need no choice of norm on the coefficient algebra. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open Filter
open scoped Classical Topology

variable {A : Type} [CommRing A] [Algebra ℝ A]

def RowLimit (u : ℕ → A) (a : A) : Prop :=
  ∀ l : A →ₗ[ℝ] ℝ, Tendsto (fun n => l (u n)) atTop (𝓝 (l a))

namespace RowLimit

variable {a b : A} {u v : ℕ → A}

theorem congr (hu : RowLimit u a) (he : ∀ᶠ n in atTop, u n = v n) : RowLimit v a :=
  fun l => (hu l).congr' (he.mono fun _ h => congrArg l h)

theorem sum {I : Type} [Fintype I] {u : I → ℕ → A} {a : I → A}
    (hu : ∀ i, RowLimit (u i) (a i)) :
    RowLimit (fun n => ∑ i, u i n) (∑ i, a i) := by
  intro l
  simp only [map_sum]
  exact tendsto_finsetSum _ fun i _ => hu i l

variable [FiniteDimensional ℝ A]

theorem unique (hu : RowLimit u a) (hv : RowLimit u b) : a = b := by
  let e := Module.finBasis ℝ A
  refine (e.sum_repr a).symm.trans (Eq.trans ?_ (e.sum_repr b))
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (· • e i) (tendsto_nhds_unique (hu (e.coord i)) (hv (e.coord i)))

theorem mul (hu : RowLimit u a) (hv : RowLimit v b) :
    RowLimit (fun n => u n * v n) (a*b) := by
  intro l
  let e := Module.finBasis ℝ A
  let L := fun i => l.comp (LinearMap.mulLeft ℝ (e i))
  have he (x y : A) : l (x*y) = ∑ i, e.coord i x * L i y := by
    conv_lhs => rw [←e.sum_repr x]
    rw [Finset.sum_mul,map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_mul_assoc,map_smul]; rfl
  simp only [he]
  exact tendsto_finsetSum _ fun i _ => (hu (e.coord i)).mul (hv (L i))

end RowLimit
end UniqueCFT.Report.Arc
end
