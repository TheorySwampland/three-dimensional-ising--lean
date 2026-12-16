module

public import UniqueCFT.Lattice.Fusion.Laplace
public import UniqueCFT.Analysis.Fusion.Paired

/-! The nonnegative cone of weighted occupation tests. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent
open scoped Classical

variable {V : Type} [DecidableEq V]

def Detector (B : Finset V) (A : Finset V → ℝ) : Prop :=
  ∃ p : V → ℝ, (∀ i ∈ B, 0 ≤ p i) ∧ A = visits B id p

namespace Detector

variable {B : Finset V} {A A' : Finset V → ℝ}

theorem nonneg (h : Detector B A) : 0 ≤ A := by
  obtain ⟨p, hp, rfl⟩ := h
  exact visits_nonneg id hp

theorem zero (B : Finset V) : Detector B 0 := by
  refine ⟨fun _ => 0, fun _ _ => le_rfl, ?_⟩
  ext; simp [visits]

theorem add (h : Detector B A) (h' : Detector B A') : Detector B (A + A') := by
  obtain ⟨p, hp, rfl⟩ := h
  obtain ⟨q, hq, rfl⟩ := h'
  refine ⟨p + q, fun i hi => add_nonneg (hp i hi) (hq i hi), ?_⟩
  ext; simp only [visits, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem smul (h : Detector B A) {a : ℝ} (ha : 0 ≤ a) : Detector B (a • A) := by
  obtain ⟨p, hp, rfl⟩ := h
  refine ⟨fun i => a * p i, fun i hi => mul_nonneg ha (hp i hi), ?_⟩
  ext; simp only [visits, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem sum {ι : Type*} {S : Finset ι} {F : ι → Finset V → ℝ}
    (h : ∀ i ∈ S, Detector B (F i)) : Detector B (∑ i ∈ S, F i) := by
  induction S using Finset.induction_on with
  | empty => simpa using zero B
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

theorem hit {v : V} (hv : v ∈ B) :
    Detector B (fun K => if v ∈ K then 1 else 0) := by
  refine ⟨fun u => if v = u then 1 else 0, fun u _ => by by_cases h : v = u <;> simp [h], ?_⟩
  ext K
  simp [visits, hv]

theorem weighted {ι : Type*} {S : Finset ι} {z : ι → V} {w : ι → ℝ}
    (hz : ∀ i ∈ S, z i ∈ B) (hw : ∀ i ∈ S, 0 ≤ w i) :
    Detector B (visits S z w) := by
  have he : visits S z w =
      ∑ i ∈ S, w i • (fun K : Finset V => if z i ∈ K then (1 : ℝ) else 0) := by
    ext; simp [visits]
  rw [he]
  exact sum fun i hi => (hit (hz i hi)).smul (hw i hi)

theorem paired_mem {m : ℕ} {X : Fin m → Finset V → ℝ}
    (h : ∀ i, Detector B (X i)) : Detector B (paired X) := by
  unfold paired
  apply Detector.smul
  · exact sum fun _ _ => sum fun _ _ => h _
  · positivity

variable {E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (g : Graph V E) {D : Finset V} {a b : V}
    {ι : Type*} (I : Finset ι) (x y : ι → V) (w : ι → ℝ)

theorem laplace (h : Detector B A) (hB : B ⊆ D)
    (hab : ∀ v ∈ D, v ∉ B → v = a ∨ v = b)
    (hw : ∀ i ∈ I, 0 ≤ w i)
    (hc : ∀ U ⊆ B, g.corrIn (D \ U) a b ≤
      ∑ i ∈ I, w i * g.corrIn (B \ U) (x i) (y i)) {t : ℝ} (ht : 0 ≤ t) :
    leg g D a b (fun K => Real.exp (-(t * A K))) ≤
      ∑ i ∈ I, w i * leg g B (x i) (y i) (fun K => Real.exp (-(t * A K))) := by
  obtain ⟨p, hp, he⟩ := h.smul ht
  have hte (K) : t * A K = visits B id p K := congrFun he K
  simp_rw [hte]
  exact laplace_le_sum g I x y w hB hab hw hc B id p (fun _ hv => hv) hp

end Detector
end UniqueCFT.Fusion

end
