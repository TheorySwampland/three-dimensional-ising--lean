module

public import UniqueCFT.Lattice.Report.Arc.Far.Interior
public import UniqueCFT.Lattice.Report.Arc.Far.Entry

/-! A family of exterior test slots about one chosen site. The
separation and the diameter scale linearly in the mesh. A single
index covers all configurations and all admissible powers. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open QFTModel.Ising3D Null Separation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open Rigidity.Profile (base_one)
open scoped TensorProduct Classical

structure InteriorSite {ι : Type*} (i : ι) (b : ℕ) (C δ : ℝ) where
  k : ℕ
  y : ι → Site
  gap : 1 ≤ δ * (b:ℝ)^k
  bound : ∀ t, (latticeRadius (y t):ℝ) ≤ C * (b:ℝ)^k
  apart : ∀ t, t ≠ i → δ * (b:ℝ)^k ≤ (latticeRadius (y t - y i):ℝ)

namespace InteriorSite

variable {ι : Type*} {i : ι} {b : ℕ} {C δ : ℝ} (hb : 2 ≤ b)

def sample (x : InteriorSite i b C δ) : Sample {t // t ≠ i} (max C δ) 1 where
  H := (b:ℝ)^x.k
  R := δ * (b:ℝ)^x.k
  u := x.y i
  v t := x.y t.val
  large := one_le_pow₀ (base_one hb).le
  wide := x.gap
  small := by rw [pow_one]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  inside := by
    rw [pow_one]
    exact (x.bound i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  marked t := by
    rw [pow_one]
    exact (x.bound t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  dist t := x.apart _ t.property

variable [Fintype ι] {B Y : Type} [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]

theorem framed (a : Y) {U : ι → Type}
    [∀ t, AddCommGroup (U t)] [∀ t, Module ℝ (U t)] [∀ t, FiniteDimensional ℝ (U t)]
    (J : ∀ t, U t →ₗ[ℝ] Local B Y) (T : ∀ t, Module.End ℝ (U t)) (v : ∀ t, U t) :
    Framed ((Sample.scale {t // t ≠ i} (max C δ) 1).pull (sample hb))
      (fun x => (sample hb x).u) (fun x => (sample hb x).width)
      (fun x : InteriorSite i b C δ =>
        omitAt (fun t => shiftA B Y (x.y t) (J t (((T t)^x.k) (v t)))) i) := by
  apply Sample.marks (V := fun t : {t // t ≠ i} => U t.val) a (sample hb)
    (fun t => J t.val) (fun t x => (T t.val ^ x.k) (v t.val))
  intro t l
  obtain ⟨Q,K,hK,h⟩ := Entry.matrix_growth hb (T t.val) (v t.val) l
  exact Scale.coarse_iff.mpr ⟨Q,K,hK,fun x => h x.k⟩

variable {A H : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]

theorem projected (a : Y) (D : Differential A B)
    (M : ι → Mark A H →ₗ[A] Local A Y) (T : ι → Module.End ℝ (Mark A H))
    (v : ι → Mark A H) :
    Framed ((Sample.scale {t // t ≠ i} (max C δ) 1).pull (sample hb))
      (fun x => (sample hb x).u) (fun x => (sample hb x).width)
      (fun x : InteriorSite i b C δ =>
        omitAt (fun t => D.project.toLinearMap.rTensor _
          (legs M (fun j => ((T j)^x.k) (v j)) x.y t)) i) := by
  let J (t : ι) : Mark A H →ₗ[ℝ] Local B Y :=
    D.project.toLinearMap.rTensor _ ∘ₗ (M t).restrictScalars ℝ
  refine (framed (i := i) (C := C) (δ := δ) hb a J T v).congr fun x => ?_
  refine congrArg (fun F => omitAt F i) (funext fun t => ?_)
  rw [legs,tensor_shift]
  rfl

end InteriorSite

end UniqueCFT.Report.Arc.Far
end
