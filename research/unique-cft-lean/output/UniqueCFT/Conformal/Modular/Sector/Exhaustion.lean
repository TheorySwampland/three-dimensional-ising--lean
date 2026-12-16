module

public import UniqueCFT.Geometry.Sector.Exhaustion
public import UniqueCFT.Geometry.Sector.Strong
public import UniqueCFT.Conformal.Modular.Inclusion.Kinematics
public import UniqueCFT.Conformal.Modular.Limit.Interior
import Mathlib.Tactic.Linarith

/-!
# Modular convergence for an increasing angular exhaustion

The common positive lower bound supplies an open exterior. The common
roof supplies an interior point. No exceptional parameter is needed
when the domains increase to the desired open set.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Sector

open Geometry.Wedge Geometry.Sector Geometry.RayCut UniqueCFT.Modular.Inclusion Filter Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {F A B C D : Profile} {c t z r : ℝ}

theorem standard_sector (G : Ground H) (hc : 0 < c) (ht : 0 < t) (h : Fits c t z F) :
    StandardAt (G.net.alg (sector F t⁻¹)) G.vacuum := by
  let U := {p : Point | p.1 < -c⁻¹ ∧ p.2.2 < 0}
  have ho : IsOpen U := (isOpen_lt continuous_fst continuous_const).inter
    (isOpen_lt (continuous_snd.comp continuous_snd) continuous_const)
  have hn : U.Nonempty := ⟨(-c⁻¹-1,0,-1), sub_lt_self _ one_pos, neg_one_lt_zero⟩
  have hx : G.net.alg U ≤ (G.net.alg (sector F t⁻¹)).commutant := by
    apply G.locality _ _ (isOpen_sector _ _) ho
    intro p hp q hq
    have hd := h.depth_bound hc hp.1
    have hv := lt_of_le_of_lt (div_nonneg (sq_nonneg _) (cone_depth hp.1).le)
      (sub_pos.mp (cone_height hp.1))
    have hu : q.1 < -c⁻¹ := hq.1
    have hw : q.2.2 < 0 := hq.2
    unfold depth at hd
    exact add_pos_of_pos_of_nonneg (mul_pos (by linarith only [hu,hd] : 0 < p.1-q.1)
      (sub_pos.mpr (hw.trans hv))) (sq_nonneg _)
  refine ⟨G.cyclic _ (isOpen_sector _ _) (h.nonempty hc ht), fun x => ?_⟩
  apply closure_mono _ (G.cyclic _ ho hn x)
  rintro _ ⟨A,rfl⟩
  exact ⟨⟨A.val,hx A.property⟩,rfl⟩

theorem strong_exhaust (G : Ground H) {U : ℕ → Set Point} {V : Set Point}
    (hV : StandardAt (G.net.alg V) G.vacuum)
    (hU : ∀ n, StandardAt (G.net.alg (U n)) G.vacuum)
    (ho : ∀ n, IsOpen (U n)) (hm : Monotone U) (he : V = ⋃ n, U n) (hr : 0 < r) :
    StrongLimit (fun n => boostAt G.vacuum (G.net.alg (U n)) r) atTop
      (boostAt G.vacuum (G.net.alg V) r) := by
  have hv : IsOpen V := he.symm ▸ isOpen_iUnion ho
  have hi : LocalLower G.net V (fun n => G.net.alg (U n)) atTop := by
    intro p hp
    rw [he] at hp
    obtain ⟨n,hn⟩ := mem_iUnion.mp hp
    exact ⟨U n, ho n, hn, (eventually_ge_atTop n).mono fun _ h => G.net.mono (hm h)⟩
  have hb : IsGLB (range fun _ : Unit => G.net.alg V) (G.net.alg V) := by
    rw [range_const]
    exact isGLB_singleton
  have hu : ToIdentity (fun _ : ℕ => (1 : Motion H)) atTop := fun _ => tendsto_const_nhds
  refine local_sandwich hV.realized (fun n => (hU n).realized) hv hi hu
    (fun _ => rfl) hb (fun _ => Eventually.of_forall fun n => ?_) hr
  rw [conjugate_one, he]
  exact G.net.mono (subset_iUnion _ n)

theorem trim_limit (G : Ground H) (hc : 0 < c) (ht : 0 < t) (h : Fits c t z F)
    (hr : 0 < r) :
    StrongLimit (fun n => boostAt G.vacuum (G.net.alg (sector (trim c t z n F) t⁻¹)) r)
      atTop (boostAt G.vacuum (G.net.alg (sector F t⁻¹)) r) :=
  strong_exhaust G (standard_sector G hc ht h)
    (fun n => standard_sector G hc ht (h.trimmed n)) (fun _ => isOpen_sector _ _)
    (fun _ _ hnm => sector_anti (h.trim_anti hnm) _) (h.exhaust ht) hr

def Identity (G : Ground H) (b : ℝ) (A B C D : Profile) (r : ℝ) : Prop :=
  boostAt G.vacuum (G.net.alg (sector A b)) r * (boostAt G.vacuum (G.net.alg (sector B b)) r)⁻¹ =
    boostAt G.vacuum (G.net.alg (sector C b)) r * (boostAt G.vacuum (G.net.alg (sector D b)) r)⁻¹

theorem four_of_trimmed (hc : 0 < c) (ht : 0 < t) (h : Corners c t z A B C D)
    (hr : 0 < r)
    (h₀ : ∀ {P Q R S}, Corners c t z P Q R S →
      Trimmed c t z P → Trimmed c t z Q → Trimmed c t z R → Trimmed c t z S →
      Identity G t⁻¹ P Q R S r) : Identity G t⁻¹ A B C D r :=
  (trim_limit G hc ht h.fit11 hr).four (trim_limit G hc ht h.fit01 hr)
    (trim_limit G hc ht h.fit10 hr) (trim_limit G hc ht h.fit00 hr)
    (Eventually.of_forall fun n => h₀ (h.trimmed n)
      (trim_compact _ _ _ _ _) (trim_compact _ _ _ _ _)
      (trim_compact _ _ _ _ _) (trim_compact _ _ _ _ _))

end UniqueCFT.Modular.Sector
end
