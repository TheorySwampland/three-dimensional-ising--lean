module

public import UniqueCFT.Lattice.Report.Null.Symmetry

/-! The symmetry needs to act on the quotient only. In particular
errors in its commutation with the reverse map may be invisible. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

variable {A E N H : Type} [CommRing A] [Algebra ℝ A] [AddCommGroup E] [Module A E]
    [AddCommGroup N] [Module A N] [AddCommGroup H] [Module A H]
    {B : Base A} {D : Mode A E N H} {P : System B D}

theorem Marker.eq_of_invisible (m : Marker P) {x y : E}
    (h : x - y ∈ LinearMap.range P.σ) : m.L x = m.L y := by
  rw [← sub_eq_zero,← map_sub]
  exact m.toReadout.kill_range h

theorem Marker.induced_mod (m : Marker P) (S : E →ₗ[A] E)
    (hr : ∀ x, S (P.R x) - P.R (S x) ∈ LinearMap.range P.σ)
    (hs : ∀ n, S (P.σ n) ∈ LinearMap.range P.σ) :
    ∃ T : H →ₗ[A] H, (∀ x, m.L (S x) = T (m.L x)) ∧ ∀ y, m.C (T y) = T (m.C y) := by
  let T := m.L.comp (S.comp m.M)
  have he (x : E) : m.L (S (P.R x)) = m.C (m.L (S x)) :=
    (m.eq_of_invisible (hr x)).trans (m.LR _)
  have hc (y : H) : m.C (T y) = T (m.C y) := by
    obtain ⟨n,hn⟩ := m.RM y
    have h := m.toReadout.kill_range (hs n)
    rw [hn,map_sub,map_sub,he] at h
    exact sub_eq_zero.mp h
  have hz : m.L.comp S - T.comp m.L = 0 := by
    refine m.vanish _ (fun n => ?_) (fun x => ?_) (fun y => ?_)
    · rw [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,
        m.toReadout.kill_range (hs n),m.Lσ,map_zero,sub_self]
    · simp only [LinearMap.sub_apply,LinearMap.comp_apply,he,m.LR,map_sub,hc]
    rw [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,m.LM]
    exact sub_self _
  exact ⟨T,fun x => sub_eq_zero.mp (LinearMap.congr_fun hz x),hc⟩

theorem Marker.equivariant_mod (m : Marker P) (hm : ∀ y, m.L (D.U y) = y)
    (S : E →ₗ[A] E) (T : H →ₗ[A] H)
    (hr : ∀ x, S (P.R x) - P.R (S x) ∈ LinearMap.range P.σ)
    (hs : ∀ n, S (P.σ n) ∈ LinearMap.range P.σ)
    (hu : ∀ y, S (D.U y) - D.U (T y) ∈ LinearMap.range P.σ) :
    (∀ x, m.L (S x) = T (m.L x)) ∧ ∀ y, m.C (T y) = T (m.C y) := by
  obtain ⟨J,hj,hc⟩ := m.induced_mod S hr hs
  have ht : J = T := by
    ext y
    have h := m.eq_of_invisible (hu y)
    rwa [hj,hm,hm] at h
  rw [← ht]
  exact ⟨hj,hc⟩

end UniqueCFT.Report.Null
end
