module

public import StressTensor.Pointwise.Shift
public import StressTensor.Primary.Basic

/-! Translating the two positive words separately changes their reflected
pairing only through the sum of the translations. -/

@[expose] public section
noncomputable section
namespace StressTensor.Pointwise

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.OsterwalderSchraderAxiom (timeReflection timeReflectionN)
open scoped Topology

/-- Only the Euclidean subgroup of the primary action is used. -/
def Rigid (K : MixedKernel) : Prop :=
  ∀ (k m : ℕ) (x : Config 2 k) (y : Config 2 m), IsSeparated x y →
    ∀ (A : Fin k → Tensor) (Q : Tensor) (v : Point 2), Q.transpose * Q = 1 →
      K k m (fun i => Q.mulVec (x i) + v) (fun j => Q.mulVec (y j) + v)
        (fun i => transform Q (A i)) = K k m x y A

variable {K : MixedKernel} {k m : ℕ} {x : Config 2 k} {y : Config 2 m}

theorem rigid_of_primary {Δ : ℝ} (h : IsPrimary Δ K) : Rigid K := by
  intro k m x y hs A Q v hQ
  simpa only [one_smul, Real.one_rpow, one_mul] using (h k m x y hs A).1 Q v 1 hQ one_pos

theorem Rigid.translate (h : Rigid K) (hs : IsSeparated x y) (A : Fin k → Tensor) (v : Point 2) :
    K k m (fun i => x i + v) (fun j => y j + v) A = K k m x y A := by
  simpa only [Matrix.one_mulVec, transform, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    using h k m x y hs A 1 v (by simp)

theorem add_time (r s : ℝ) : (Pi.single 0 r : Point 2) + Pi.single 0 s = Pi.single 0 (r+s) := by
  funext d
  by_cases h : d = 0 <;> simp [h]

theorem reflect_time (p : Point 2) (t : ℝ) :
    timeReflection 2 (p + Pi.single 0 t) + Pi.single 0 t = timeReflection 2 p := by
  funext d
  by_cases h : d = 0 <;> simp [timeReflection, h]

/-- The relative translation parameter is the length of the added gap. -/
def ray (K : MixedKernel) (u v : PositiveWord) (t : ℝ) : ℝ :=
  K (u.k + v.k) (u.m + v.m)
    (Fin.append (timeReflectionN 2 u.x) (fun i => v.x i + Pi.single 0 t))
    (Fin.append (timeReflectionN 2 u.y) (fun i => v.y i + Pi.single 0 t))
    (Fin.append (fun i => transform (Matrix.diagonal Reflection.timeSign) (u.polarization i))
      v.polarization)

theorem ray_shift (K : MixedKernel) (u v : PositiveWord) {t : ℝ} (ht : 0 ≤ t) :
    ray K u v t = reflectedPairing K u (shift v t ht) := rfl

@[simp] theorem ray_zero (K : MixedKernel) (u v : PositiveWord) :
    ray K u v 0 = reflectedPairing K u v := by rw [ray_shift K u v le_rfl, shift_zero]

private theorem translate_append {a b : ℕ} (u : Config 2 a) (v : Config 2 b) (s t : ℝ) :
    (fun i => Fin.append (timeReflectionN 2 (fun j => u j + Pi.single 0 s))
      (fun j => v j + Pi.single 0 t) i + Pi.single 0 s) =
      Fin.append (timeReflectionN 2 u) (fun j => v j + Pi.single 0 (s+t)) := by
  funext i
  cases i using Fin.addCases with
  | left i =>
    simp only [Fin.append_left, timeReflectionN, reflect_time]
  | right i =>
    simp only [Fin.append_right, add_assoc, add_time, add_comm t s]

theorem pair_shift (he : Rigid K) (u v : PositiveWord) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    reflectedPairing K (shift u s hs) (shift v t ht) = ray K u v (s+t) := by
  let A := Fin.append (fun i => transform (Matrix.diagonal Reflection.timeSign) (u.polarization i))
    v.polarization
  have h := he.translate (Reflection.mirror_separated (shift u s hs) (shift v t ht))
    A (Pi.single 0 s)
  simp only [shift, translate_append] at h
  exact h.symm

theorem ray_continuous (h : Primary.Regular K) (u v : PositiveWord) :
    ContinuousOn (ray K u v) (Set.Ici 0) := by
  let A := Fin.append (fun i => transform (Matrix.diagonal Reflection.timeSign) (u.polarization i))
    v.polarization
  have ht : Continuous (fun t : ℝ => (Pi.single 0 t : Point 2)) := by
    apply continuous_pi
    intro i
    by_cases hi : i = 0
    · simp only [hi, Pi.single_eq_same]
      exact continuous_id
    · simp only [Pi.single_eq_of_ne hi]
      exact continuous_const
  have hmap {a b : ℕ} (x : Config 2 a) (y : Config 2 b) : Continuous (fun t : ℝ =>
      Fin.append (timeReflectionN 2 x) (fun i => y i + Pi.single 0 t)) :=
    (Fin.continuous_append a b).comp
      (continuous_const.prodMk (continuous_pi fun _ => continuous_const.add ht))
  exact (h _ _ A).comp ((hmap u.x v.x).prodMk (hmap u.y v.y)).continuousOn
    (fun t ht => Reflection.mirror_separated u (shift v t ht))

theorem ray_comm {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    (hm : HasSeparatedLimit ν z ℓ K) (he : Rigid K)
    (u v : PositiveWord) {t : ℝ} (ht : 0 ≤ t) : ray K u v t = ray K v u t := by
  have h := pair_shift he v u ht le_rfl
  rw [shift_zero, add_zero] at h
  rw [ray_shift K u v ht, reflected_pairing_comm hm, h]

end StressTensor.Pointwise
end
