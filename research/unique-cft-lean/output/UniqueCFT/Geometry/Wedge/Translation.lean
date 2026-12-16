module

public import UniqueCFT.Geometry.Wedge.Plane
public import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Translation covariance and strong closure

Transport a commutant inclusion back from a pair of slightly translated
regions. Strong operator closure follows directly from the double
commutant property.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Wedge

open Filter Set
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A strongly continuous group of spacetime translations. -/
structure Translation (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  op : Point → H →L[ℂ] H
  zero : op 0 = 1
  add : ∀ a b, op (a + b) = op a * op b
  iso : ∀ a, Isometry (op a)
  strong : ∀ ξ, ContinuousAt (fun a => op a ξ) 0

theorem mem_of_strong [CompleteSpace H] {ι : Type*} {l : Filter ι} [l.NeBot]
    {M : VonNeumannAlgebra H} {A : ι → H →L[ℂ] H} {B : H →L[ℂ] H}
    (ha : ∀ᶠ i in l, A i ∈ M) (hb : ∀ ξ, Tendsto (fun i => A i ξ) l (𝓝 (B ξ))) :
    B ∈ M := by
  rw [← M.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
  intro C hC
  ext ξ
  have h₁ := (C.continuous.tendsto _).comp (hb ξ)
  have h₂ := hb (C ξ)
  refine tendsto_nhds_unique (h₁.congr' ?_) h₂
  filter_upwards [ha] with i hi
  have he := VonNeumannAlgebra.mem_commutant_iff.mp hC _ hi
  exact congrArg (fun T : H →L[ℂ] H => T ξ) he.symm

namespace Translation

variable (T : Translation H)

def act (a : Point) (B : H →L[ℂ] H) := T.op a * B * T.op (-a)

theorem mul_neg (a : Point) : T.op a * T.op (-a) = 1 := by
  rw [← T.add, add_neg_cancel, T.zero]

theorem neg_mul (a : Point) : T.op (-a) * T.op a = 1 := by
  rw [← T.add, neg_add_cancel, T.zero]

theorem act_add (a b : Point) (B : H →L[ℂ] H) :
    T.act a (T.act b B) = T.act (a + b) B := by
  simp only [act, neg_add_rev, T.add, mul_assoc]

theorem act_mul (a : Point) (B C : H →L[ℂ] H) :
    T.act a (B * C) = T.act a B * T.act a C := by
  unfold act
  simp only [mul_assoc]
  rw [← mul_assoc (T.op (-a)) (T.op a), T.neg_mul, one_mul]

theorem act_inv (a : Point) (B : H →L[ℂ] H) : T.act (-a) (T.act a B) = B := by
  rw [T.act_add, neg_add_cancel]
  simp [act, T.zero]

variable {ι : Type*} {l : Filter ι} {a b : ι → Point}

theorem tendsto_op (ha : Tendsto a l (𝓝 0)) (ξ : H) :
    Tendsto (fun i => T.op (a i) ξ) l (𝓝 ξ) := by
  simpa [T.zero, Function.comp_def] using (T.strong ξ).tendsto.comp ha

theorem tendsto_act (ha : Tendsto a l (𝓝 0)) (B : H →L[ℂ] H) (ξ : H) :
    Tendsto (fun i => T.act (a i) B ξ) l (𝓝 (B ξ)) := by
  have hm : Tendsto (fun i => -a i) l (𝓝 0) := by simpa using ha.neg
  have hb := (B.continuous.tendsto _).comp (T.tendsto_op hm ξ)
  have ht := (tendsto_iff_dist_tendsto_zero.mp hb).add
    (tendsto_iff_dist_tendsto_zero.mp (T.tendsto_op ha (B ξ)))
  rw [zero_add] at ht
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) ht
  have hd := dist_triangle (T.op (a i) (B (T.op (-a i) ξ))) (T.op (a i) (B ξ)) (B ξ)
  rw [(T.iso _).dist_eq] at hd
  exact hd

variable [CompleteSpace H]

/-- Covariance uses the preimage convention for shifted regions. -/
def Covariant (N : Set Point → VonNeumannAlgebra H) : Prop :=
  ∀ (a : Point) (S : Set Point) (B : H →L[ℂ] H), B ∈ N (shifted a S) ↔ T.act a B ∈ N S

variable {T} {N : Set Point → VonNeumannAlgebra H}

theorem Covariant.pull (hc : T.Covariant N) {S : Set Point} {B : H →L[ℂ] H}
    (hB : B ∈ (N S).commutant) (a : Point) :
    T.act (-a) B ∈ (N (shifted a S)).commutant := by
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro C hC
  have he := VonNeumannAlgebra.mem_commutant_iff.mp hB _ ((hc a S C).mp hC)
  have hm := congrArg (T.act (-a)) he
  rwa [T.act_mul, T.act_mul, T.act_inv] at hm

theorem Covariant.close [l.NeBot] (hc : T.Covariant N) {S U : Set Point}
    (ha : Tendsto a l (𝓝 0)) (hb : Tendsto b l (𝓝 0))
    (h : ∀ᶠ i in l, (N (shifted (a i) S)).commutant ≤ N (shifted (b i) U)) :
    (N S).commutant ≤ N U := by
  intro B hB
  have hba : Tendsto (fun i => b i + -a i) l (𝓝 0) := by simpa using hb.add ha.neg
  refine mem_of_strong ?_ (T.tendsto_act hba B)
  filter_upwards [h] with i hi
  rw [← T.act_add]
  exact (hc (b i) U _).mp (hi (hc.pull hB (a i)))

end Translation
end UniqueCFT.Geometry.Wedge
end
