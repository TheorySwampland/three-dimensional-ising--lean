module

public import UniqueCFT.Analysis.Rigidity.Velocity.ThinJoint
public import UniqueCFT.Analysis.Rigidity.Velocity.Sample
public import UniqueCFT.Analysis.Rigidity.Velocity.RefineHelly
public import UniqueCFT.Analysis.Rigidity.Velocity.Angles
public import UniqueCFT.Analysis.Rigidity.Velocity.Fixed
import Mathlib.Logic.Equiv.Fin.Basic

/-! On a common small ball we can refine the angular constraints to
any fixed depth, retaining simultaneous velocities on a prescribed
finite number of points. The tolerance is chosen before the speed
constant and the radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Metric Set Filter Module
open scoped Topology Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} {C ε : ℝ} {K : E → Set E} {F : E → ℝ} {n : ℕ}

theorem ThinTogether.step (h : ThinTogether S C ε K (n + (n*finrank ℝ E+1)))
    (hc : ∀ x, Convex ℝ (K x)) (hk : ∀ x, IsCompact (K x)) :
    ThinTogether S C ε (thin S C ε 1 K) n := by
  intro p hp
  let m := n*finrank ℝ E+1
  have hm : finrank ℝ (Fin n → E)+1 ≤ m := by simp [m,Module.finrank_pi_fintype]
  have he (q : Fin m → Fin n × S) : ∃ V, ∀ i, V ∈ thinCheck S C ε K p (q i) := by
    let z : Fin n ⊕ Fin m → E := Sum.elim p (fun i => (q i).2.val)
    have hz (i) : z i ∈ S := by
      cases i with
      | inl i => exact hp i
      | inr i => exact (q i).2.property
    obtain ⟨W,hW⟩ := h.pull finSumFinEquiv hz
    refine ⟨fun i => W (.inl i),fun t => ?_⟩
    exact ⟨⟨fun i => hW.1 (.inl i),fun i j => hW.2 (.inl i) (.inl j)⟩,
      hW.1 (.inl (q t).1),W (.inr t),hW.1 (.inr t),hW.2 (.inl (q t).1) (.inr t)⟩
  obtain ⟨V,hV⟩ := helly_sample hm (thinCheck_convex hc p) (thinCheck_compact hk p) he
  refine ⟨V,fun i => ?_,fun i j => (hV (i,⟨_,hp i⟩)).1.2 i j⟩
  exact ⟨(hV (i,⟨_,hp i⟩)).1.1 i,fun y hy => (hV (i,⟨y,hy⟩)).2.2⟩

theorem ThinTogether.refined (k : ℕ)
    (h : ThinTogether S C ε K (order (finrank ℝ E) k n))
    (hc : ∀ x, Convex ℝ (K x)) (hk : ∀ x, IsCompact (K x)) :
    ThinTogether S C ε (thin S C ε k K) n := by
  induction k generalizing n with
  | zero => exact h
  | succ k ih =>
    rw [order] at h
    exact (ih h).step (thin_convex hc k) (thin_compact hk k)

theorem thin_points (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (k n : ℕ) (hε : 0 < ε) :
    ∃ C ≥ (1:ℝ), ∃ r > (0:ℝ), ThinTogether (closedBall 0 r) C ε
      (thin (closedBall 0 r) C ε k (body F C)) n := by
  let N := order (finrank ℝ E) k n
  have hs := simultaneous (sign_select ((Fin N → E) × ℝ))
  obtain ⟨C,hC,he⟩ := angles hs hF hz hn hε
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp he
  refine ⟨C,hC,r,hr,ThinTogether.refined k ?_ (body_convex F C) (body_compact F C)⟩
  intro p hp
  have hp' : p ∈ closedBall (0:Fin N → E) r := mem_closedBall_zero_iff.mpr
    ((pi_norm_le_iff_of_nonneg hr.le).mpr fun i => mem_closedBall_zero_iff.mp (hp i))
  obtain ⟨V,hV,hW⟩ := h hp'
  exact ⟨V,hV,hW⟩

theorem thin_body (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (k : ℕ) (hε : 0 < ε) :
    ∃ C ≥ (1:ℝ), ∃ r > (0:ℝ), ∀ x ∈ closedBall (0:E) r,
      (thin (closedBall 0 r) C ε k (body F C) x).Nonempty := by
  obtain ⟨C,hC,r,hr,h⟩ := thin_points hF hz hn k 1 hε
  refine ⟨C,hC,r,hr,fun x hx => ?_⟩
  obtain ⟨V,hV⟩ := h (fun _ => x) (fun _ => hx)
  exact ⟨V 0,hV.1 0⟩

end UniqueCFT.Rigidity.Velocity
end
