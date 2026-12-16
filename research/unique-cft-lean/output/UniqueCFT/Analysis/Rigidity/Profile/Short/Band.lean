module

public import UniqueCFT.Analysis.Rigidity.Profile.Short.Estimate
public import UniqueCFT.Analysis.Rigidity.Profile.Grid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The filter of lattice approaches to a marked pair, with the
remaining marks in a fixed neighborhood of a compact set. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile.Short

open Filter Set
open scoped Topology

variable {ι : Type*} {b d : ℕ} {r a : ℝ} {i : ι} {S : Set (Config ι)}

abbrev Nodes (ι : Type*) := Grid (Option ι × Fin 3)

abbrev Index (ι : Type*) := ℕ × Config ι × Nodes ι

def gapGrid (i : ι) (z : Nodes ι) := placeGrid z none - placeGrid z (some i)

theorem site_gapGrid (b n : ℕ) (i : ι) (z : Nodes ι) :
    site b n (gapGrid i z) = gap i (site b n z) := by
  funext k
  change (((placeGrid z none k - placeGrid z (some i) k : ℤ):ℝ)/(b:ℝ)^n) = _
  rw [Int.cast_sub,sub_div]
  rfl

def position (b d : ℕ) (j : Index ι) : Config (Option ι) := site b (level d j.1) j.2.2

def scale (b : ℕ) (j : Index ι) : ℝ := (b:ℝ)^j.1

variable [Fintype ι]

def active (b d : ℕ) (S : Set (Config ι)) (i : ι) (r : ℝ) (j : Index ι) : Prop :=
  j.2.1 ∈ S ∧ dist (drop (position b d j)) j.2.1 ≤ r ∧
    scale b j/2 ≤ (b:ℝ)^level d j.1 * radius i (position b d j) ∧
    (b:ℝ)^level d j.1 * radius i (position b d j) ≤ 2*(b:ℝ)^d*scale b j

def zone (b d : ℕ) (S : Set (Config ι)) (i : ι) (r : ℝ) : Filter (Index ι) :=
  comap Prod.fst atTop ⊓ 𝓟 {j | active b d S i r j}

theorem eventually_zone {P : Index ι → Prop} :
    (∀ᶠ j in zone b d S i r, P j) ↔
      ∀ᶠ k in atTop, ∀ x ∈ S, ∀ z : Nodes ι,
        let y := site b (level d k) z
        let T := (b:ℝ)^k
        let H := (b:ℝ)^level d k
        dist (drop y) x ≤ r → T/2 ≤ H*radius i y → H*radius i y ≤ 2*(b:ℝ)^d*T →
          P (k,x,z) := by
  rw [zone,eventually_inf_principal,eventually_comap]
  constructor
  · intro h
    filter_upwards [h] with k hk x hx z
    dsimp only
    intro hy h₁ h₂
    exact hk (k,x,z) rfl ⟨hx,hy,h₁,h₂⟩
  intro h
  filter_upwards [h] with k hk
  rintro ⟨n,x,z⟩ he ⟨hx,hy,h₁,h₂⟩
  change n = k at he
  subst n
  exact hk x hx z hy h₁ h₂

theorem zone_active : ∀ᶠ j in zone b d S i r, active b d S i r j :=
  eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)

theorem zone_mono (ha : a ≤ r) : zone b d S i a ≤ zone b d S i r :=
  inf_le_inf_left _ (principal_mono.mpr fun _ h => ⟨h.1,h.2.1.trans ha,h.2.2⟩)

theorem zone_level : Tendsto Prod.fst (zone b d S i r) atTop := tendsto_inf_left tendsto_comap

theorem zone_small (hb : 2 ≤ b) (hd : 0 < d) (ha : 0 < a) :
    ∀ᶠ j in zone b d S i r, radius i (position b d j) ≤ a := by
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (one_lt_pow₀ (base_one hb) hd.ne')).comp
    (zone_level (b := b) (d := d) (S := S) (i := i) (r := r))
  filter_upwards [zone_active,ht.eventually (eventually_ge_atTop (2*(b:ℝ)^d/a))] with j hu hx
  change 2*(b:ℝ)^d/a ≤ ((b:ℝ)^d)^j.1 at hx
  rw [←pow_mul,Nat.mul_comm,pow_mul,div_le_iff₀ ha] at hx
  have he := hu.2.2.2
  rw [level_pow,pow_succ',mul_assoc,scale,mul_comm (2*(b:ℝ)^d)] at he
  have hp := pow_pos (base_pos hb) j.1
  exact le_of_mul_le_mul_left (((mul_le_mul_iff_right₀ hp).mp he).trans hx) (pow_pos hp _)

end UniqueCFT.Rigidity.Profile.Short
end
