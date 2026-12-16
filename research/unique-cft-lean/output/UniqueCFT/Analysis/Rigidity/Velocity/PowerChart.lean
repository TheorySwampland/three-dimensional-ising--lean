module

public import UniqueCFT.Analysis.Rigidity.Velocity.PowerRatio
public import UniqueCFT.Analysis.Rigidity.Velocity.AngularFamily
import Mathlib.Tactic.Positivity

/-! All monomial comparisons through one prescribed degree use one
analytic probe. The degree is chosen before the velocity bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Power

open Set Filter
open scoped Topology RealInnerProductSpace Classical

abbrev Index (ι : Type*) (m : ℕ) := (ι × ι) × Fin m
abbrev Pair (ι : Type*) (m : ℕ) := Index ι m × Index ι m
abbrev Chart (E ι : Type*) (m : ℕ) := (ι → E) × (Pair ι m → ℝ)

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : ℝ} {m : ℕ}

def length (p : ι → E) (a : Index ι m) := size a.2.val (chord p a.1)

def scale (p V : ι → E) (a : Index ι m) := slope a.2.val (chord p a.1) (chord V a.1)

def ratios (p : ι → E) (a : Pair ι m) :=
  scaleRatio (length p a.1) (length p a.2)

def Ordered (m : ℕ) (p V : ι → E) :=
  ∀ a b : Index ι m, 0 < length p a → length p a ≤ length p b → scale p V b ≤ scale p V a + 1

variable [Fintype ι]

def position (i : ι) : Chart E ι m →L[ℝ] E :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)

def diff (a : Index ι m) : Chart E ι m →L[ℝ] E := position a.1.2 - position a.1.1

def offset (a : Pair ι m) : Chart E ι m →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj a).comp (ContinuousLinearMap.snd ℝ _ _)

def observable (c : Pair ι m → ℝ) (a : Pair ι m) : Chart E ι m → ℝ :=
  test a.1.2.val a.2.2.val (diff a.1) (diff a.2) (offset a) (c a)

def probes (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : Pair ι m → ℝ) : Finset (Chart E ι m → ℝ) :=
  Finset.univ.image (fun a => ⇑(offset a)) ∪ Finset.univ.image (observable c)

theorem analytic_probes (c : Pair ι m → ℝ) :
    ∀ f ∈ probes E c, AnalyticAt ℝ f 0 ∧ f 0 = 0 := by
  intro f hf
  rcases Finset.mem_union.mp hf with h|h
  · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨(offset (E := E) a).analyticAt _,map_zero (offset (E := E) a)⟩
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
  exact analytic _ _ _ _ _ _

theorem ordered (p V : Chart E ι m) (c t : Pair ι m → ℝ)
    (hs : ∀ a, safeRatio C 1 1 (c a) (t a))
    (hr : ratios p.1 = t) (hc : p.2 = t - c)
    (hf : ∀ f ∈ probes E c, ∃ k ∈ Icc (1:ℝ) C, fderiv ℝ f p V = k*f p) :
    Ordered m p.1 V.1 := by
  intro a b
  have h₁ := hf _ (Finset.mem_union_left _ (Finset.mem_image_of_mem
    (fun u => ⇑(offset (E := E) u)) (Finset.mem_univ (a,b))))
  rw [(offset (E := E) (a,b)).hasFDerivAt.fderiv] at h₁
  have h₂ := hf _ (Finset.mem_union_right _ (Finset.mem_image_of_mem
    (observable (E := E) c) (Finset.mem_univ (a,b))))
  have h₃ : c (a,b) + offset (a,b) p = t (a,b) := by
    change c (a,b) + p.2 (a,b) = t (a,b)
    rw [hc,Pi.sub_apply,add_comm,sub_add_cancel]
  exact compare (m := a.2.val) (n := b.2.val) (A := diff (E := E) a) (B := diff (E := E) b)
    (congrFun hr (a,b)) h₃ (hs (a,b)) h₁ h₂

omit [InnerProductSpace ℝ E] [Fintype ι] in
theorem length_pos (p : ι → E) (a : Index ι m) (h : 0 < ‖chord p a.1‖) :
    0 < length p a := pow_pos (sq_pos_of_pos h) _

omit [InnerProductSpace ℝ E] [Fintype ι] in
theorem length_le (p : ι → E) (a b : Index ι m)
    (h : ‖chord p a.1‖^(a.2.val+1) ≤ ‖chord p b.1‖^(b.2.val+1)) : length p a ≤ length p b := by
  unfold length size
  rw [← pow_mul,← pow_mul,mul_comm 2,mul_comm 2,pow_mul,pow_mul]
  exact pow_le_pow_left₀ (by positivity) h 2

end UniqueCFT.Rigidity.Velocity.Power
end
