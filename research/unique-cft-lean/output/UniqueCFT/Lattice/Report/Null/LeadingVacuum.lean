module

public import UniqueCFT.Lattice.Report.Null.LeadingFiber
public import UniqueCFT.Lattice.Report.Null.ProjectedShift
public import UniqueCFT.Lattice.Report.Arc.Divergence

/-! A positive energy projected mark kills constants. Enlarging the
invisible subspace by the constant line removes the vacuum resonance
of the second translation difference at energy two. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open TensorProduct
open scoped TensorProduct

variable {A E H K N V : Type} [CommRing A] [Algebra ℝ A]
    [AddCommGroup E] [Module A E] [AddCommGroup H] [Module A H]
    [AddCommGroup K] [Module A K] [AddCommGroup N] [Module A N]
    [AddCommGroup V] [Module A V]
    {B : Base A} {D : Mode A E N H} {P : System B D}
    {T S I : Module.End A E} {b k : ℕ} {c : A}

def withConstants (M : Submodule A E) (u : E) : Submodule A E :=
  M ⊔ Submodule.span A {u}

omit [Algebra ℝ A] in
theorem withConstants_mem (M : Submodule A E) (u : E) : u ∈ withConstants M u :=
  le_sup_right (a := M) (Submodule.subset_span (Set.mem_singleton u))

omit [Algebra ℝ A] in
theorem withConstants_le (M : Submodule A E) (u : E) : M ≤ withConstants M u := le_sup_left

theorem NoLeading.withConstants {M : Submodule A E}
    (h : NoLeading B M P.R S I c k V) (u : E) :
    NoLeading B (Null.withConstants M u) P.R S I c k V :=
  fun Y F hf hr hn => h Y F hf hr (fun x hx => hn x (withConstants_le M u hx))

theorem Marker.projected_shift_constant (m : Marker P)
    (u : E) (hu : m.L u = 0) (htu : T u = u)
    (p : H →ₗ[A] V) (j : V →ₗ[A] H) (hj : ∀ y, p (j y) = y)
    (hc : ∀ y, p (m.C y) = p (m.C (j (p y))))
    (hS : ∀ x, p (m.L (S x)) = p (m.L x)) (hI : ∀ x, p (m.L (I x)) = p (m.L x))
    (ht : ∀ x ∈ LinearMap.range P.σ, T x ∈ LinearMap.range P.σ)
    (hr : ∀ x, T (P.R x) = P.R ((T^b) x))
    (hs : ∀ x, T (S x) = S (T x)) (hi : ∀ x, T (I (T x)) = I x)
    (hp : ∀ k : ℕ, 0 < k →
      NoLeading B (withConstants (LinearMap.range P.σ) u) P.R S I ((b:A)^k*D.value) k V)
    (hk : ∃ n : ℕ, ∀ x, m.L (((T-1)^n) x) = 0) :
    ∀ x, p (m.L (T x)) = p (m.L x) := by
  let M := withConstants (LinearMap.range P.σ) u
  have h : B.Small 1 ((p.comp (m.C.comp j))-D.value • LinearMap.id) := by
    intro y
    have he := B.push p (m.Cbase (j y))
    rw [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,map_sub,map_smul,hj] at he
    exact he
  refine leading_invariant (M := M) (L := p.comp m.L) h ?_ ?_ ?_ ?_ hs hi hS hI hp ?_
  · intro x
    rw [LinearMap.comp_apply,m.LR,hc]
    rfl
  · intro x hx
    obtain ⟨z,hz,y,hy,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [LinearMap.comp_apply,map_add,m.toReadout.kill_range hz,map_smul,hu,smul_zero,
      add_zero,map_zero]
  · intro x hx
    obtain ⟨z,hz,y,hy,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [map_add,map_smul,htu]
    exact M.add_mem (withConstants_le _ _ (ht _ hz))
      (M.smul_mem _ (withConstants_mem _ _))
  · intro x
    rw [hr,sub_self]
    exact M.zero_mem
  obtain ⟨n,hn⟩ := hk
  exact ⟨n,fun x => by rw [LinearMap.comp_apply,hn,map_zero]⟩

end UniqueCFT.Report.Null
end
