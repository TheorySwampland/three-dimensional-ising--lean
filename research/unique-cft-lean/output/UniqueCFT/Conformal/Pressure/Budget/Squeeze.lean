module

public import UniqueCFT.Conformal.Pressure.Budget.Padding
import Mathlib.Tactic.Linarith

/-! The modular boost on each moving cut is squeezed by two
opposite small frame changes. The resulting convergence of the
canonical profile flows is strong on every vector. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Budget

open Geometry.Wedge Filter Set
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : System H} {G : Ground H} {K : Kinematics G}
    {h : Profile} {g : ℕ → Profile}

private theorem squeezed {M : VonNeumannAlgebra H} {A : ℕ → VonNeumannAlgebra H}
    {V : ℕ → Motion H} (hr : Realized S.modular M)
    (ha : ∀ n, Realized S.modular (A n)) (hv : ToIdentity V atTop)
    (hf : ∀ n, V n S.modular.vacuum = S.modular.vacuum)
    (hl : ∀ᶠ n in atTop, conjugate (V n) M ≤ A n)
    (hu : ∀ᶠ n in atTop, conjugate (V n) (A n) ≤ M) (r : ℝ) (h : 0 < r) :
    StrongLimit (fun n => S.modular.boost (A n) r) atTop (S.modular.boost M r) := by
  have hi (n) : (V n)⁻¹ S.modular.vacuum = S.modular.vacuum :=
    (congrArg ((V n).symm) (hf n)).symm.trans ((V n).symm_apply_apply _)
  have hc : CoreFor (eventual (fun n => conjugate (V n)⁻¹ (A n)) atTop) M := by
    intro T hT
    apply VonNeumannAlgebra.mem_commutant_iff.mpr
    intro B hB
    apply hT
    filter_upwards [hl] with n hn
    exact conjugate_le.mp hn hB
  have hb : IsGLB (range (fun _ : Unit => M)) M := by
    rw [range_const]
    exact isGLB_singleton
  exact sandwich hr ha hv.inv hi hv hf hc hb (fun _ => hu) h

theorem flow_limit (hr : Realized S.modular (S.net.cut 0)) (hs : S.Strong)
    (ha : Allowed h) (hg : ∀ n, Allowed (g n))
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x, |g n x - h x| ≤ ε*(1+x^2)) (t : ℝ) :
    StrongLimit (fun n => S.flow (g n) t) atTop (S.flow h t) := by
  obtain ⟨d,hd,ht,hp⟩ := exists_padding he
  let V n := S.flow (parabola (d n) 0 (d n)) 1
  have hv : ToIdentity V atTop := hs.padding ht (Eventually.of_forall hd)
  have hf : ∀ n, V n S.modular.vacuum = S.modular.vacuum :=
    fun n => (S.path (Allowed.parabolic (hd n) 0 (d n))).fix 1
  refine (S.path ha).strongLimit (fun n => S.path (hg n))
    (squeezed (S := S) (hr.path (S.path ha)) (fun n => hr.path (S.path (hg n))) hv hf ?_ ?_) t
  · filter_upwards [hp] with n hn
    exact padding_le S (hd n) (fun x => (abs_le.mp (hn x)).2)
  filter_upwards [hp] with n hn
  apply padding_le S (hd n)
  intro x
  linarith only [(abs_le.mp (hn x)).1]

end UniqueCFT.Entropy.Pressure.Budget
end
