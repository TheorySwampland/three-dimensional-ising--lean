module

public import UniqueCFT.Model.Report.Spatial.Physical
public import UniqueCFT.Model.Report.Split
public import UniqueCFT.Lattice.Report.Spatial.CubeAction

/-! The odd-ratio spectral chart can be selected with the entire cube
action on its letters. All generators act on the same magnetic kernel
and the same finite alphabet. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Spatial

open QFTModel.Ising3D Filter Selection MeasureTheory _root_.UniqueCFT.Report.Radial
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {J : Type} [Group J] [Fintype J]
    {G : Set LawProfile} {x : LawProfile} {r : ℝ} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a} {g : Gain P}
    {V : Set LawProfile} {C : Chart P n w a D.slot g V}

theorem Action.spectral_neighborhood (D₀ : Action J)
    (hD : ∀ j, (D₀.motion j).rigid.pull p.test = p.test)
    (hs : StableOn (magneticOrbit ν p) G) (hc : G ⊆ clusterSet (magneticOrbit ν p))
    (hx : x ∈ G) (hr : r < 1/2) (hp : tsupport ⇑p.test ⊆ Metric.closedBall 0 r) :
    ∃ P : Protocol ν p, Nonempty (Restart.Marker P) ∧ Nonempty (MenuAction D₀ P.menu) ∧
      ∃ (i : P.menu.I) (V : Set LawProfile), IsOpen V ∧ x ∈ V ∧
      ∀ w : Weight, w.value^8*(3/4)<1 → ∀ᶠ n : ℕ in atTop, Odd n → ∀ (a : P.menu.A),
        ∃ (D : Step P n w a) (C : Chart P n w a D.slot (D.policy V) V),
          D.slot = i ∧ ∀ y ∈ G ∩ V, ∃ R : Physical D C y, R.Spectral := by
  obtain ⟨P,hM,hA,i,V,ho,hx',h⟩ := D₀.physical_neighborhood hD hs hc hx hr hp
  refine ⟨P,hM,hA,i,V,ho,hx',fun w hw => ?_⟩
  filter_upwards [h,Physical.eventually_spectral P w hw] with n hn ht ho' a
  obtain ⟨D,C,hi,hc⟩ := hn w a
  refine ⟨D,C,hi,fun y hy => ?_⟩
  obtain ⟨R⟩ := hc y hy
  exact ⟨R,ht ho' R⟩

theorem Cube.spectral (ν : CriticalState) :
    ∃ p : NormalizationTest, ∀ G : Set LawProfile, StableOn (magneticOrbit ν p) G →
      G ⊆ clusterSet (magneticOrbit ν p) → ∀ x ∈ G,
      ∃ P : Protocol ν p, Nonempty (Restart.Marker P) ∧ Nonempty (MenuAction Cube.action P.menu) ∧
        ∃ (i : P.menu.I) (V : Set LawProfile), IsOpen V ∧ x ∈ V ∧
        ∀ w : Weight, w.value^8*(3/4)<1 → ∀ᶠ n : ℕ in atTop, Odd n → ∀ (a : P.menu.A),
          ∃ (D : Step P n w a) (C : Chart P n w a D.slot (D.policy V) V),
            D.slot = i ∧ ∀ y ∈ G ∩ V, ∃ R : Physical D C y, R.Spectral := by
  obtain ⟨p,r,hr,hp,hD⟩ := Cube.action.exists_test
  exact ⟨p,fun _ hs hc _ hx => Cube.action.spectral_neighborhood hD hs hc hx hr hp⟩

theorem MenuAction.central_fixed (q : MenuAction Cube.action P.menu)
    (R : Physical D C x) (hs : R.Spectral) :
    ∀ᵐ X ∂R.μ.toMeasure, ∀ b,
      (R.K (Spatial.central.sample X)).mass (q.act Cube.negative b) = (R.K X).mass b := by
  have h := (q.symmetric Cube.negative).fixed hs.odd R.sound R.eligible R.stationary
  change ∀ᵐ X ∂R.μ.toMeasure, ∀ b,
    (R.K (Cube.negative.motion.rigid.sample X)).mass (q.act Cube.negative b) = (R.K X).mass b at h
  rw [Cube.motion_negative] at h
  exact h

end UniqueCFT.Report.Spatial
end
