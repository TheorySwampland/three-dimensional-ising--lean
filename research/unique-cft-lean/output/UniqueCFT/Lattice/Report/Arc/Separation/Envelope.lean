module

public import UniqueCFT.Lattice.Report.Arc.Separation.Scale
public import UniqueCFT.Lattice.Report.Arc.Product
public import UniqueCFT.Lattice.Report.Null.RapidMap
import Mathlib.Tactic.Positivity

/-! Uniform envelopes in the auxiliary table argument and finite
sums in a coefficient algebra. The degree in the diameter may
depend on the chosen scalar row. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Separation.Scale

open Null TensorProduct
open scoped Classical TensorProduct

variable {ι κ : Type*} {s : Scale ι} {A : Type} [CommRing A] [Algebra ℝ A]

theorem uniform [Nonempty κ] {f : ι × κ → ℝ}
    (hf : (s.pull Prod.fst).Bound f) :
    ∃ g : ι → ℝ, s.Bound g ∧ ∀ i k, |f (i,k)| ≤ g i := by
  let g := fun i => ⨆ k : κ, |f (i,k)|
  obtain ⟨Q,hQ⟩ := hf
  have hn (i) : 0 ≤ g i := Real.iSup_nonneg fun _ => abs_nonneg _
  refine ⟨g,⟨Q,fun N => ?_⟩,fun i k => ?_⟩
  · obtain ⟨C,hC,hc⟩ := hQ N
    refine ⟨C,hC,fun i => ?_⟩
    rw [abs_of_nonneg (hn i),← le_div_iff₀' (pow_pos (s.gap_pos i) N)]
    exact ciSup_le fun k => (le_div_iff₀' (pow_pos (s.gap_pos i) N)).mpr (hc (i,k))
  obtain ⟨C,_,hc⟩ := hQ 0
  exact le_ciSup (f := fun k => |f (i,k)|) ⟨C*s.extent i^Q,by
    rintro _ ⟨t,rfl⟩
    simpa only [pull,Function.comp_apply,pow_zero,one_mul] using hc (i,t)⟩ k

theorem Bound.exists_le {f : ι → ℝ} (h : s.Bound f) (N : ℕ) :
    ∃ Q : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, s.gap i^N * |f i| ≤ C*s.extent i^Q := by
  obtain ⟨Q,hQ⟩ := h
  exact ⟨Q,hQ N⟩

theorem Bound.sum_le {τ : Type*} {g : ι → ℝ} {f : τ → ι → ℝ} (t : Finset τ)
    (h : ∀ k, s.Bound (f k)) (hg : ∀ i, |g i| ≤ ∑ k ∈ t, f k i) : s.Bound g :=
  (sum t h).le hg

def Value (s : Scale ι) (x : ι → A) := ∀ l : A →ₗ[ℝ] ℝ, s.Bound (fun i => l (x i))

variable {x y : ι → A}

theorem Value.pull (hx : s.Value x) (u : κ → ι) : (s.pull u).Value (fun k => x (u k)) :=
  fun l => (hx l).pull u

theorem Value.slow (hx : s.Value x) : s.coarse.Value x := fun l => (hx l).slow

theorem Value.congr (hx : s.Value x) (he : ∀ i, x i = y i) : s.Value y :=
  (funext he : x = y) ▸ hx

theorem Value.add (hx : s.Value x) (hy : s.Value y) : s.Value (fun i => x i + y i) :=
  fun l => ((hx l).add (hy l)).congr fun _ => (map_add _ _ _).symm

theorem Value.sub (hx : s.Value x) (hy : s.Value y) : s.Value (fun i => x i - y i) :=
  fun l => ((hx l).sub (hy l)).congr fun _ => (map_sub _ _ _).symm

theorem Value.smul (hx : s.Value x) {c : ι → ℝ} (hc : s.coarse.Bound c) :
    s.Value (fun i => c i • x i) := by
  intro l
  simp only [map_smul,smul_eq_mul]
  exact (hx l).left hc

theorem Value.mul [FiniteDimensional ℝ A] (hx : s.Value x) (hy : s.coarse.Value y) :
    s.Value (fun i => x i * y i) := by
  intro l
  let b := Module.finBasis ℝ A
  let G := fun k i => b.coord k (x i) * (l.comp (LinearMap.mulLeft ℝ (b k))) (y i)
  have h (k) : s.Bound (G k) := (hx _).mul (hy _)
  refine (sum Finset.univ h).congr fun i => ?_
  change _ = l (x i * y i)
  conv_rhs => rw [←b.sum_repr (x i)]
  simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul]
  rfl

theorem Value.left [FiniteDimensional ℝ A] (hx : s.Value x) (hy : s.coarse.Value y) :
    s.Value (fun i => y i * x i) := (hx.mul hy).congr fun _ => mul_comm _ _

end UniqueCFT.Report.Arc.Separation.Scale
end
