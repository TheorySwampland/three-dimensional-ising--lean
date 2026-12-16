module

public import UniqueCFT.Analysis.Rigidity.Ward.Channel
public import UniqueCFT.Analysis.Rigidity.Ward.Three

/-! The lower-order three-point dilation law forces the precise
transformation law for the energy-three short-distance coefficient
paired with a separated scalar mark. The near point is sampled only
while distinct from the outer two. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Profile (Config separation extend)
open Filter Real
open scoped Topology

variable {α E V : Type*} [Fintype α] {W : α → Type*}
    [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : E →L[ℝ] E} {w : E} {p z : Position}
    {K : Kernel (Option (Fin 2)) E V} {G : ∀ i, Position → W i} {a : α}
    {T : ∀ i, Position → E → E → W i →L[ℝ] V}

def TripleExpansion (K : Kernel (Option (Fin 2)) E V) (w : E) (G : ∀ i, Position → W i)
    (T : ∀ i, Position → E → E → W i →L[ℝ] V) : Prop :=
  ∀ p, p ≠ 0 → ∀ v u,
    Expands (fun z => K (extend (pairAt p) z) (extendSlots ![v,u] w))
      (fun i z => T i p v u (G i z))

theorem Channels.paired (h : Channels a G)
    (hk : WardLaw D K) (hs : ∀ y ∈ (separation (Option (Fin 2))).region, Joint K y)
    (hw : D w = 0) (hc : TripleExpansion K w G T)
    (hp : p ≠ 0) (hz : z ≠ 0) (s : ℝ) (v u : E) :
    exp (9*s) • T a (exp s • p) v u (G a (exp s • z)) =
      T a p (flow D s v) (flow D s u) (G a z) := by
  have ha := hc _ (smul_ne_zero (exp_pos s).ne' hp) v u
  have hb := hc _ hp (flow D s v) (flow D s u)
  refine h.extract (smul_ne_zero (exp_pos s).ne' hz) hz
    (Expands.smul (L := fun i => T i (exp s • p) v u) ha (exp (9*s))) hb ?_
  have ht : Tendsto (fun n : ℕ => h.r^n • z) atTop (𝓝 0) := by
    simpa using! (tendsto_pow_atTop_nhds_zero_of_lt_one h.ratio.1.le h.ratio.2).smul_const z
  filter_upwards [ht.eventually (eventually_ne_nhds hp.symm)] with n hn
  rw [smul_comm (h.r^n) (exp s)]
  exact triple_dilation hk hs hw hp (smul_ne_zero (pow_ne_zero _ h.ratio.1.ne') hz) hn v u s

end UniqueCFT.Rigidity.Ward
end
