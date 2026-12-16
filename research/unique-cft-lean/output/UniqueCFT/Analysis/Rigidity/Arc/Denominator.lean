module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Adjoin.FG
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Ring

/-! The affine chart with coordinates fᵢ/h. Clearing the unit ideal
in this chart gives a single homogeneous integral dependence relation.
The degree is allowed to depend on the entry h. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

open Algebra

variable {R : Type*} [CommRing R] {ι : Type*}

/-- Homogeneous form of integral dependence on the ideal of the entries. -/
def Dependent (f : ι → R) (h : R) : Prop :=
  ∃ n : ℕ, h^(n+1) ∈ Ideal.span (Set.range f) *
    (Ideal.span (Set.range f) ⊔ Ideal.span {h})^n

namespace Chart

variable {K : Type*} [Field K] [Algebra R K]
    {h : R} {f : ι → R} {I J : Ideal R} {x y : K}

def ratio (K : Type*) [Field K] [Algebra R K] (f : ι → R) (h : R) (i : ι) : K :=
  algebraMap R K (f i) / algebraMap R K h

def domain (K : Type*) [Field K] [Algebra R K] (f : ι → R) (h : R) : Subalgebra R K :=
  adjoin R (Set.range (ratio K f h))

theorem noetherian [Finite ι] [IsNoetherianRing R] :
    IsNoetherianRing (domain K f h) :=
  isNoetherianRing_of_fg (Subalgebra.fg_def.mpr ⟨_,Set.finite_range _,rfl⟩)

/-- A numerator of degree d more than the variable part n. -/
def Numerator (h : R) (J I : Ideal R) (d : ℕ) (x : K) : Prop :=
  ∃ n : ℕ, ∃ a ∈ I*J^n, x * algebraMap R K h ^ (n+d) = algebraMap R K a

theorem Numerator.add {d : ℕ} (hx : Numerator h J I d x) (hy : Numerator h J I d y)
    (hh : h ∈ J) : Numerator h J I d (x+y) := by
  obtain ⟨n,a,ha,he⟩ := hx
  obtain ⟨m,b,hb,hb'⟩ := hy
  refine ⟨n+m,a*h^m+b*h^n,add_mem ?_ ?_,?_⟩
  · rw [pow_add,← mul_assoc]
    exact Ideal.mul_mem_mul ha (Ideal.pow_mem_pow hh m)
  · rw [add_comm n m,pow_add,← mul_assoc]
    exact Ideal.mul_mem_mul hb (Ideal.pow_mem_pow hh n)
  rw [add_mul,map_add,map_mul,map_mul,map_pow,map_pow,← he,← hb']
  ring

theorem Numerator.mul {d : ℕ} (hx : Numerator h J I d x) (hy : Numerator h J 1 0 y) :
    Numerator h J I d (x*y) := by
  obtain ⟨n,a,ha,he⟩ := hx
  obtain ⟨m,b,hb,hb'⟩ := hy
  rw [one_mul] at hb
  refine ⟨n+m,a*b,?_,?_⟩
  · rw [pow_add,← mul_assoc]
    exact Ideal.mul_mem_mul ha hb
  rw [map_mul,← he,← hb']
  ring

theorem numerator (hz : algebraMap R K h ≠ 0) (hh : h ∈ J) (hf : ∀ i, f i ∈ J)
    (hx : x ∈ domain K f h) : Numerator h J 1 0 x := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    refine ⟨1,f i,by simpa using hf i,?_⟩
    simp only [ratio,Nat.add_zero,pow_one,div_mul_cancel₀ _ hz]
  | algebraMap r => exact ⟨0,r,by simp [Ideal.one_eq_top],by simp⟩
  | add x y _ _ hx hy => exact hx.add hy hh
  | mul x y _ _ hx hy => exact hx.mul hy

def coord (K : Type*) [Field K] [Algebra R K] (f : ι → R) (h : R) (i : ι) :
    domain K f h :=
  ⟨ratio K f h i,subset_adjoin (Set.mem_range_self _)⟩

def center (K : Type*) [Field K] [Algebra R K] (f : ι → R) (h : R) :
    Ideal (domain K f h) :=
  Ideal.span (Set.range (coord K f h))

theorem center_numerator (hz : algebraMap R K h ≠ 0) (hh : h ∈ J)
    (hf : ∀ i, f i ∈ J) {u : domain K f h} (hu : u ∈ center K f h) :
    Numerator h J (Ideal.span (Set.range f)) 1 (u : K) := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    refine ⟨0,f i,?_,?_⟩
    · rw [pow_zero,mul_one]
      exact Ideal.subset_span (Set.mem_range_self _)
    change ratio K f h i * _ = _
    simp [ratio,div_mul_cancel₀ _ hz]
  | zero => exact ⟨0,0,zero_mem _,by simp⟩
  | add _ _ _ _ hx hy => exact hx.add hy hh
  | smul a x _ hx =>
    change Numerator h J _ 1 ((a : K) * (x : K))
    rw [mul_comm]
    exact hx.mul (numerator hz hh hf a.property)

theorem proper [IsDomain R] [IsFractionRing R K] (hh : h ≠ 0) (hd : ¬Dependent f h) :
    center K f h ≠ ⊤ := by
  intro he
  have hi := IsFractionRing.injective R K
  have hz : algebraMap R K h ≠ 0 := fun he => hh (hi (he.trans (map_zero _).symm))
  let J := Ideal.span (Set.range f) ⊔ Ideal.span ({h} : Set R)
  have hh' : h ∈ J := le_sup_right (a := Ideal.span (Set.range f))
    (Ideal.subset_span (Set.mem_singleton h))
  have hf : ∀ i, f i ∈ J := fun i =>
    le_sup_left (b := Ideal.span ({h} : Set R)) (Ideal.subset_span (Set.mem_range_self i))
  obtain ⟨n,a,ha,he⟩ := center_numerator hz hh' hf
    (show (1 : domain K f h) ∈ center K f h by rw [he]; exact Submodule.mem_top)
  have he' : h^(n+1) = a := hi (by simpa using he)
  exact hd ⟨n,he'.symm ▸ ha⟩

end Chart
end UniqueCFT.Rigidity.Arc
end
