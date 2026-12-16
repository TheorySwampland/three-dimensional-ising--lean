module

public import UniqueCFT.Lattice.Report.Arc.Far.Bundle
public import UniqueCFT.Lattice.Report.Arc.Far.Sample
import NonzeroQFT.AtlasUpperCubeGeometry

/-! Finite-dimensional marker vectors can vary with the scale.
After expanding them in one fixed basis, polynomial growth in each
real coordinate suffices for the exterior approximation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open QFTModel.Ising3D Null Separation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped TensorProduct Classical

variable {ι τ : Type*} {B Y : Type} [CommRing B] [Algebra ℝ B]
    {s : Scale ι} {k : ι → ℕ} {u v : ι → Site} {J K : ι → Local B Y}

theorem Framed.linear {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (a : Y) (hk : near s k) (hv : Short s (fun i => latticeRadius (v i)))
    (hd : ∀ i, k i + k i < latticeRadius (v i-u i)) (M : V →ₗ[ℝ] Local B Y)
    (f : ι → V) (hf : ∀ l : V →ₗ[ℝ] ℝ, s.coarse.Bound (fun i => l (f i))) :
    Framed s u k (fun i => shiftA B Y (v i) (M (f i))) := by
  let b := Module.finBasis ℝ V
  let G := fun j i => b.coord j (f i) • shiftA B Y (v i) (M (b j))
  have h (j) : Framed s u k (G j) :=
    (Framed.translate a hk hv hd (M (b j))).smul (hf (b.coord j))
  refine (Framed.sum Finset.univ h).congr fun i => ?_
  conv_rhs => rw [← b.sum_repr (f i)]
  simp only [map_sum,map_smul,LinearMap.map_smul_of_tower]
  rfl

variable [FiniteDimensional ℝ B] [Fintype τ]

theorem Framed.marks {V : τ → Type} [∀ t, AddCommGroup (V t)] [∀ t, Module ℝ (V t)]
    [∀ t, FiniteDimensional ℝ (V t)] (a : Y) (hk : near s k) (x : ι → τ → Site)
    (hx : ∀ t, Short s (fun i => latticeRadius (x i t)))
    (hd : ∀ i t, k i+k i < latticeRadius (x i t-u i))
    (M : ∀ t, V t →ₗ[ℝ] Local B Y) (f : ∀ t, ι → V t)
    (hf : ∀ t, ∀ l : V t →ₗ[ℝ] ℝ, s.coarse.Bound (fun i => l (f t i))) :
    Framed s u k (fun i => Far.bundle (fun t => shiftA B Y (x i t) (M t (f t i)))) :=
  Framed.bundle (F := fun t i => shiftA B Y (x i t) (M t (f t i))) fun t =>
    Framed.linear a hk (hx t) (fun i => hd i t) (M t) (f t) (hf t)

theorem Sample.marks {V : τ → Type} [∀ t, AddCommGroup (V t)] [∀ t, Module ℝ (V t)]
    [∀ t, FiniteDimensional ℝ (V t)] {C : ℝ} {A : ℕ} (a : Y) (g : ι → Sample τ C A)
    (M : ∀ t, V t →ₗ[ℝ] Local B Y) (f : ∀ t, ι → V t)
    (hf : ∀ t, ∀ l : V t →ₗ[ℝ] ℝ,
      ((scale τ C A).pull g).coarse.Bound (fun i => l (f t i))) :
    Framed ((scale τ C A).pull g) (fun i => (g i).u) (fun i => (g i).width)
      (fun i => Far.bundle (fun t => shiftA B Y ((g i).v t) (M t (f t i)))) :=
  Framed.marks a ((near_width τ C A).pull g) (fun i => (g i).v)
    (fun t => (short_v τ C A t).pull g) (fun i t => (g i).apart t) M f hf

end UniqueCFT.Report.Arc.Far
end

