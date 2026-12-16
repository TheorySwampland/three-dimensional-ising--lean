module

public import UniqueCFT.Lattice.Report.Spatial.Menu
public import UniqueCFT.Lattice.Report.Spatial.Coordinate
public import UniqueCFT.Lattice.Report.Null.TableParity

/-! Pullback of a localized reading by the simultaneous permutations
of the sites and the recorded alphabet. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Spatial

open QFTModel.Ising3D Null
open scoped Classical

variable {G A : Type} [Group G] [Fintype G] (D : Action G)
    {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}

namespace Action

theorem box_stable (m : ℕ) : D.Stable (box m) := by
  simpa only [Annulus.core,Annulus.radius,div_one,Nat.floor_natCast] using
    D.core_stable (m:ℝ) 1

theorem box_symm (m : ℕ) (g : G) {i : Site} (hi : i ∈ box m) :
    (D.motion g).site.symm i ∈ box m := by
  apply (D.box_stable m g _).mp
  rwa [Equiv.apply_symm_apply]

private theorem grid_injective : Function.Injective (latticePoint 1) := by
  intro x y h
  funext i
  have he := congrFun h i
  simpa [latticePoint] using he

theorem site_mul (g h : G) (i : Site) :
    (D.motion (g*h)).site i = (D.motion g).site ((D.motion h).site i) := by
  apply grid_injective
  rw [← (D.motion (g*h)).point,D.mul,(D.motion h).point,(D.motion g).point]

theorem site_one (i : Site) : (D.motion 1).site i = i := by
  apply grid_injective
  rw [← (D.motion 1).point,D.one]

theorem site_inv (g : G) (i : Site) : (D.motion g⁻¹).site i = (D.motion g).site.symm i := by
  apply (D.motion g).site.injective
  rw [← D.site_mul,mul_inv_cancel,D.site_one,Equiv.apply_symm_apply]

def transport (φ : G →* Equiv.Perm A) (g : G) (x : Site → A) : Site → A :=
  φ g ∘ x ∘ (D.motion g).site.symm

theorem transport_site (φ : G →* Equiv.Perm A) (g : G) (x : Site → A) (i : Site) :
    D.transport φ g x ((D.motion g).site i) = φ g (x i) := by
  simp only [transport,Function.comp_apply,Equiv.symm_apply_apply]

theorem transport_mul (φ : G →* Equiv.Perm A) (g h : G) (x : Site → A) :
    D.transport φ (g*h) x = D.transport φ g (D.transport φ h x) := by
  funext i
  simp only [transport,Function.comp_apply,← D.site_inv,mul_inv_rev,D.site_mul,map_mul,
    Equiv.Perm.mul_apply]

theorem transport_one (φ : G →* Equiv.Perm A) (x : Site → A) :
    D.transport φ 1 x = x := by
  funext i
  simp only [transport,Function.comp_apply,← D.site_inv,inv_one,D.site_one,map_one]
  rfl

def reading (φ : G →* Equiv.Perm A) (g : G) : Module.End ℝ (localized A) :=
  tableMotion (D.motion g).site.symm (fun m _ => D.box_symm m g) (φ g)

theorem reading_apply (φ : G →* Equiv.Perm A) (g : G) (f : localized A)
    (x : Site → A) : (D.reading φ g f).val x = f.val (D.transport φ g x) := rfl

def representation (φ : G →* Equiv.Perm A) : G →* Module.End ℝ (localized A) where
  toFun g := D.reading φ g⁻¹
  map_one' := by
    apply LinearMap.ext
    intro f
    refine Subtype.ext (funext fun x => ?_)
    change f.val (D.transport φ (1:G)⁻¹ x) = f.val x
    rw [inv_one,D.transport_one]
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    refine Subtype.ext (funext fun x => ?_)
    change f.val (D.transport φ (g*h)⁻¹ x) =
      f.val (D.transport φ h⁻¹ (D.transport φ g⁻¹ x))
    rw [mul_inv_rev,D.transport_mul]

end Action

theorem Motion.site_sub (g : Motion) (i j : Site) :
    g.site (i-j) = g.site i - g.site j := by
  have he (x y : Site) : latticePoint 1 (x-y) = latticePoint 1 x - latticePoint 1 y := by
    funext k
    simp [latticePoint]
  apply Action.grid_injective
  rw [← g.point,he,g.map_sub,g.point,g.point,he]

theorem Motion.site_add (g : Motion) (i j : Site) :
    g.site (i+j) = g.site i + g.site j := by
  have h := g.site_sub (i+j) j
  rw [add_sub_cancel_right] at h
  exact (sub_eq_iff_eq_add.mp h.symm)

theorem Motion.site_zero (g : Motion) : g.site 0 = 0 := by
  have h := g.site_sub 0 0
  rwa [sub_self,sub_self] at h

theorem MenuAction.reading_spin {D : Action G} (q : MenuAction D P.menu) (g : G)
    (f : localized P.menu.A) :
    D.reading q.act g (tableSpin P.menu.flip f) =
      tableSpin P.menu.flip (D.reading q.act g f) := by
  refine Subtype.ext (funext fun x => ?_)
  rw [tableSpin_apply,D.reading_apply,D.reading_apply,tableSpin_apply]
  exact congrArg f.val (funext fun i => (q.flip g _).symm)

end UniqueCFT.Report.Spatial
end
