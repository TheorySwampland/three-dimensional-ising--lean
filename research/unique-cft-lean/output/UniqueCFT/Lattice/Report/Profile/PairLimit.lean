module

public import UniqueCFT.Lattice.Report.Profile.Pair
public import UniqueCFT.Lattice.Report.Arc.CoordinateLimit

/-! Assemble all real readings of the rescaled pair into an
algebra-valued bilinear form. The two module laws follow directly
from the finite lattice samples. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open Filter Rigidity.Profile Arc
open scoped Topology

variable {A Y E : Type} [CommRing A] [Algebra ℝ A] [AddCommGroup E] [Module A E]

private theorem assemble [FiniteDimensional ℝ A] (u : ℕ → A)
    (h : ∀ l : A →ₗ[ℝ] ℝ, ∃ c : ℝ, Tendsto (fun j => l (u j)) atTop (𝓝 c)) :
    ∃ a : A, RowLimit u a := by
  let b := Module.finBasis ℝ A
  choose c hc using fun i => h (b.coord i)
  refine ⟨∑ i, c i • b i,?_⟩
  intro l
  have he (j : ℕ) : l (u j) = ∑ i, b.coord i (u j) * l (b i) := by
    conv_lhs => rw [← b.sum_repr (u j)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul l _ _
  simp only [he,map_sum,map_smul,smul_eq_mul]
  exact tendsto_finsetSum _ fun i _ => (hc i).mul_const _

private theorem sum_limit {u v : ℕ → A} {a b : A} (hu : RowLimit u a) (hv : RowLimit v b) :
    RowLimit (fun j => u j + v j) (a+b) := by
  intro l
  simp only [map_add]
  exact (hu l).add (hv l)

private theorem scale_limit {u : ℕ → A} {a : A} (c : A) (hu : RowLimit u a) :
    RowLimit (fun j => c • u j) (c • a) :=
  fun l => hu (l.comp (LinearMap.mulLeft ℝ c))

theorem bilinear_limit [FiniteDimensional ℝ A] (G : ℕ → E →ₗ[A] E →ₗ[A] A)
    (h : ∀ u v, ∀ l : A →ₗ[ℝ] ℝ, ∃ c : ℝ, Tendsto (fun j => l (G j u v)) atTop (𝓝 c)) :
    ∃ H : E →ₗ[A] E →ₗ[A] A, ∀ u v, RowLimit (fun j => G j u v) (H u v) := by
  choose H hH using fun u v => assemble (fun j => G j u v) (h u v)
  refine ⟨LinearMap.mk₂ A H ?_ ?_ ?_ ?_,hH⟩
  · intro u v w
    apply (hH (u+v) w).unique
    simpa only [map_add,LinearMap.add_apply] using sum_limit (hH u w) (hH v w)
  · intro c u v
    apply (hH (c • u) v).unique
    simpa only [map_smul,LinearMap.smul_apply] using scale_limit c (hH u v)
  · intro u v w
    apply (hH u (v+w)).unique
    simpa only [map_add] using sum_limit (hH u v) (hH u w)
  intro c u v
  apply (hH u (c • v)).unique
  simpa only [map_smul] using scale_limit c (hH u v)

def PairLimit (ℓ : Local A Y →ₗ[A] A) (J : E →ₗ[A] Local A Y)
    (C : E ≃ₗ[A] E) (n : ℕ) (p : Point (Fin 3)) (H : E →ₗ[A] E →ₗ[A] A) : Prop :=
  ∀ u v, RowLimit (fun j => pairSample ℓ J C n p j u v) (H u v)

theorem PairLimit.exists_of_readings [FiniteDimensional ℝ A]
    {ℓ : Local A Y →ₗ[A] A} {J : E →ₗ[A] Local A Y} {C : E ≃ₗ[A] E} {n : ℕ}
    {p : Point (Fin 3)} (h : ∀ u v, ∀ l : A →ₗ[ℝ] ℝ, ∃ c : ℝ,
      Tendsto (fun j => l (pairSample ℓ J C n p j u v)) atTop (𝓝 c)) :
    ∃ H, PairLimit ℓ J C n p H := bilinear_limit _ h

end UniqueCFT.Report.Profile
end
