module

public import UniqueCFT.Lattice.Report.Null.Normalize
public import UniqueCFT.Lattice.Report.Null.Orthogonal
import Mathlib.Tactic.Abel

/-! A readout is determined by its restriction to the marked section.
It therefore intertwines every symmetry of the system as soon as its
basis is normalized on the original section. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

variable {A E N H : Type} [CommRing A] [Algebra ℝ A] [AddCommGroup E] [Module A E]
    [AddCommGroup N] [Module A N] [AddCommGroup H] [Module A H]
    {B : Base A} {D : Mode A E N H} {P : System B D}

theorem Marker.vanish (m : Marker P) (X : E →ₗ[A] H) (hs : ∀ n, X (P.σ n) = 0)
    (hr : ∀ x, X (P.R x) = m.C (X x)) (hm : ∀ y, X (m.M y) = 0) :
    X = 0 := by
  have small (k : ℕ) : B.Small k X := by
    induction k with
    | zero =>
      intro x
      rw [Base.layer_zero]
      exact Submodule.mem_top
    | succ k ih =>
      intro x
      obtain ⟨n,hn⟩ := D.right x
      have h₁ := ih.push (P.lift n)
      have h₂ := ih.push (P.near (D.G x))
      have h₃ := ih.push (m.Mbase (D.m x))
      have h₄ := m.Cbase.push (ih (D.G x))
      rw [add_comm 1 k] at h₁ h₂ h₃
      let V := B.layer H (k+1)
      have hx := V.add_mem (V.sub_mem (V.sub_mem h₁ h₂) h₃) h₄
      simp only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,hn,map_sub,
        map_smul,hr,hs,hm] at hx
      convert hx using 1
      abel
  exact (small B.order).order_eq_zero

theorem Marker.induced (m : Marker P) (S : E →ₗ[A] E)
    (hr : ∀ x, S (P.R x) = P.R (S x))
    (hs : ∀ n, S (P.σ n) ∈ LinearMap.range P.σ) :
    ∃ T : H →ₗ[A] H, (∀ x, m.L (S x) = T (m.L x)) ∧ ∀ y, m.C (T y) = T (m.C y) := by
  let T := m.L.comp (S.comp m.M)
  have hc (y : H) : m.C (T y) = T (m.C y) := by
    obtain ⟨n,hn⟩ := m.RM y
    have h := m.toReadout.kill_range (hs n)
    rw [hn,map_sub,hr,map_sub,m.LR] at h
    exact sub_eq_zero.mp h
  have he : m.L.comp S - T.comp m.L = 0 := by
    refine m.vanish _ (fun n => ?_) (fun x => ?_) (fun y => ?_)
    · rw [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,
        m.toReadout.kill_range (hs n),m.Lσ,map_zero,sub_self]
    · simp only [LinearMap.sub_apply,LinearMap.comp_apply,hr,m.LR,map_sub,hc]
    rw [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,m.LM]
    exact sub_self _
  exact ⟨T,fun x => sub_eq_zero.mp (LinearMap.congr_fun he x),hc⟩

theorem Marker.equivariant (m : Marker P) (hm : ∀ y, m.L (D.U y) = y)
    (S : E →ₗ[A] E) (T : H →ₗ[A] H) (hr : ∀ x, S (P.R x) = P.R (S x))
    (hs : ∀ n, S (P.σ n) ∈ LinearMap.range P.σ)
    (hu : ∀ y, S (D.U y) = D.U (T y)) :
    (∀ x, m.L (S x) = T (m.L x)) ∧ ∀ y, m.C (T y) = T (m.C y) := by
  obtain ⟨J,hj,hc⟩ := m.induced S hr hs
  have ht : T = J := by
    ext y
    have h := hj (D.U y)
    rwa [hu,hm,hm] at h
  rw [ht]
  exact ⟨hj,hc⟩

end UniqueCFT.Report.Null
end
