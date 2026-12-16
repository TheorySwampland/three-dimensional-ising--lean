module

public import UniqueCFT.Conformal.Sector.Transfer.Panel
public import UniqueCFT.Conformal.Sector.Radius
public import UniqueCFT.Geometry.Sector.Transfer.Limit
public import UniqueCFT.Geometry.Sector.Level.Value

/-! Recover the reading of a genuine finite diamond from bounded
profiles. The convergence is proved by transferring compact changes
and exhausting the constant cone from within. It does not follow
from an assertion about the intersection of the larger algebras. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sector

open Geometry.Sector Geometry.Sector.Transfer Geometry.Wedge Geometry.Cone
open UniqueCFT.Modular.Inclusion UniqueCFT.Modular.Sector
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open GNS.Spectrum Filter Set
open scoped Topology

variable {ν : CriticalState} {q : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} {hμ : IsSubsequentialScalingLimit ν q a μ}
    {hR : IsWightmanReconstruction μ R} {x : GNS.space R}
    (h : AllCorners (completedGround hμ hR))
    (hr : Removes (completedGround hμ hR))
    (hv : ProfileValue Level.bounded (reading (completedGround hμ hR) x))

include h hr hv

theorem clipped_parabola {c t z : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hq : Admits (completedGround hμ hR) x (parabola t z c))
    (ha : Admits (completedGround hμ hR) x (const c)) :
    Clipped (reading (completedGround hμ hR) x) (parabola t z c) := by
  have he := hr (inv_pos.mpr ht) (F := const c)
    ⟨continuous_const,c,c,hc,fun _ => ⟨le_rfl,le_rfl⟩⟩
  have hh := reading_limit hc ht hq ha he
    (fun n => (expanding hc ht z n).both_lower)
    (fun n => (expanding hc ht z n).both_upper)
    (eventually_flat hc ht z)
  apply clipped_of_exhaustion hc ht z hv _ hh
  · intro m
    let p := expanding hc ht z m
    have hu := two_disk_gain h hr p hq ha
    have hu' := two_disk_gain h hr p.other hq ha
    have hu'' := two_sides h p hq ha
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (p.c + p.t*p.m^2))] with n hn
    exact p.both_gain hv hu hu' hu'' (hn.trans (le_add_of_nonneg_right one_pos.le))
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop c)] with n hn
    have h₁ : const c ≤ clip (parabola t z c) n := fun y =>
      le_min ((Fits.roof ht c z).lower y) (hn.trans (le_add_of_nonneg_right one_pos.le))
    have h₂ : clip (parabola t z c) n ≤ parabola t z c := fun _ => min_le_left _ _
    exact (ha.between hq h₁ h₂).anti hq h₂

theorem clipped_disk {t : ℝ}
    (hq : Admits (completedGround hμ hR) x (vertical t))
    (ha : ∀ c : ℝ, 0 < c → Admits (completedGround hμ hR) x (const c))
    (Q : Profile) (hd : Disk t Q) :
    Clipped (reading (completedGround hμ hR) x) Q := by
  obtain ⟨b,z,c,hb,hc,rfl⟩ := hd.form
  exact clipped_parabola h hr hv hc hb
    ((ha c hc).between hq (Fits.roof hb c z).lower hd.upper) (ha c hc)

end UniqueCFT.Entropy.Sector
end
