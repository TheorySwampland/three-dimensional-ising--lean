module

public import UniqueCFT.Lattice.Report.Null.LeadingEven

/-! Translation invariance for a projected mark. This form covers a
projection onto the common fixed subspace of a finite symmetry group
without requesting a particular averaging formula. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

variable {A E H N V : Type} [CommRing A] [Algebra ℝ A] [AddCommGroup E] [Module A E]
    [AddCommGroup H] [Module A H] [AddCommGroup N] [Module A N]
    [AddCommGroup V] [Module A V] {B : Base A} {D : Mode A E N H} {P : System B D}
    {T S I : Module.End A E} {b : ℕ}

theorem Marker.projected_shift (m : Marker P)
    (p : H →ₗ[A] V) (j : V →ₗ[A] H) (hj : ∀ y, p (j y) = y)
    (hc : ∀ y, p (m.C y) = p (m.C (j (p y))))
    (hS : ∀ x, p (m.L (S x)) = p (m.L x)) (hI : ∀ x, p (m.L (I x)) = p (m.L x))
    (ht : ∀ x ∈ LinearMap.range P.σ, T x ∈ LinearMap.range P.σ)
    (hr : ∀ x, T (P.R x) - P.R ((T^b) x) ∈ LinearMap.range P.σ)
    (hs : ∀ x, T (S x) = S (T x)) (hi : ∀ x, T (I (T x)) = I x)
    (hp : ∀ k : ℕ, 0 < k →
      NoLeading B (LinearMap.range P.σ) P.R S I ((b:A)^k*D.value) k V)
    (hk : ∃ n : ℕ, ∀ x, m.L (((T-1)^n) x) = 0) :
    ∀ x, p (m.L (T x)) = p (m.L x) := by
  have h : B.Small 1 ((p.comp (m.C.comp j))-D.value • LinearMap.id) := by
    intro y
    have he := B.push p (m.Cbase (j y))
    rw [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,map_sub,map_smul,hj] at he
    exact he
  refine leading_invariant (L := p.comp m.L) h ?_ ?_ ht hr hs hi hS hI hp ?_
  · intro x
    rw [LinearMap.comp_apply,m.LR,hc]
    rfl
  · intro x hx
    rw [LinearMap.comp_apply,m.toReadout.kill_range hx,map_zero]
  obtain ⟨n,hn⟩ := hk
  exact ⟨n,fun x => by rw [LinearMap.comp_apply,hn,map_zero]⟩

theorem Marker.projected_transfer (m : Marker P) (p : H →ₗ[A] V) (j : V →ₗ[A] H)
    (hc : ∀ y, p (m.C y) = p (m.C (j (p y)))) (x : E) :
    p (m.L (P.R x)) = p (m.C (j (p (m.L x)))) := by rw [m.LR,hc]

end UniqueCFT.Report.Null
end
