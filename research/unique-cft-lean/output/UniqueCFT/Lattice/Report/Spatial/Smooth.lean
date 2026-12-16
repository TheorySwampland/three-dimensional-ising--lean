module

public import UniqueCFT.Lattice.Report.Spatial.Sensor
public import UniqueCFT.Lattice.Report.Restart.Smoothed

/-! The common change of orientation costs nothing in mean total
variation and commutes with smoothness of the letter readings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Spatial.Action

open QFTModel.Ising3D Coupling Restart
open Annulus (core)
open scoped Classical

variable {G : Type} [Group G] [Fintype G] (D : Action G)
    {A : Type} [Fintype A] {ν : CriticalState} {p : NormalizationTest}
    {F H : Sensor A} {a r d : ℝ}

theorem read_size (g : G) (S : Finset RealTest) (X : TemperedField) :
    readSize S ((D.motion g).rigid.sample X) =
      readSize (S.image (D.motion g).rigid.pull) X := by
  unfold readSize
  rw [Finset.sum_image]
  · rfl
  exact Function.Injective.injOn (Function.LeftInverse.injective (D.motion g).rigid.push_pull)

theorem curve (g : G) {f : TemperedField → ℝ} {S : Finset RealTest} {C : ℝ}
    (hf : Curve f S C) : Curve (f ∘ (D.motion g).rigid.sample)
      (S.image (D.motion g).rigid.pull) C := by
  refine ⟨hf.nonneg,fun X Y => ?_,fun X Y => ?_⟩
  · rw [← D.read_size]
    exact hf.change _ _
  obtain ⟨l,hl⟩ := hf.affine ((D.motion g).rigid.sample X) ((D.motion g).rigid.sample Y)
  refine ⟨l,fun s t hs ht => ?_⟩
  rw [← D.read_size]
  exact hl s t hs ht

theorem turned_tame (hf : TameSensor F) : TameSensor (D.turned F) := by
  intro z
  obtain ⟨S,C,h⟩ := hf z.2
  have hh := (D.curve z.1⁻¹ h).affine_map (coin G) 0
  simp only [zero_add] at hh
  exact ⟨_,_,hh⟩

theorem turned_near (ha : 0 < a) (hf : F.Supported ν p a (core r a))
    (h : Near ν p r a d F H) : Near ν p r a d (D.turned F) (D.turned H) := by
  have hs := D.core_stable r a
  let f := fun x => (F.rule ν p a (core r a) x).distance (H.rule ν p a (core r a) x)
  let q := microscopic ν (core r a)
  have hm (g : G) : q.mean (fun x => f (hs.pattern g x)) = q.mean f := by
    have he := hs.mean_symm ν g (fun x => f (hs.pattern g x))
    simpa only [Equiv.apply_symm_apply] using he.symm
  refine ⟨D.turned_support ha hs h.1,le_trans (le_of_eq ?_) h.2⟩
  have he (x) :
      ((D.turned F).rule ν p a (core r a) x).distance
          ((D.turned H).rule ν p a (core r a) x) =
        ∑ g : G, coin G * f (hs.pattern g x) := by
    rw [Law.distance,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [D.turned_rule ha hs hf,D.turned_rule ha hs h.1,← mul_sub,
      abs_mul,abs_of_pos (coin_pos G),← Finset.mul_sum]
    rfl
  simp_rw [he]
  change q.mean _ = q.mean f
  rw [Law.mean]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Eq.trans (b := ∑ _ : G, coin G * q.mean f) ?_ (coin_sum G _)
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← hm g,Law.mean,Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _

end UniqueCFT.Report.Spatial.Action
end
