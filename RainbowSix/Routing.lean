import RainbowSix.Swaps
import RainbowSix.Paths

namespace RainbowSix
namespace Swap

variable {V : Type} [DecidableEq V]

/-- Every scheduled exchange uses a real edge of its declared color. -/
def Valid (G : Graph V) (e : Swap V) : Prop :=
  G.adj e.left e.right = true ∧ G.color e.left e.right = e.color

/-- Sorted colors; two different exchanges of one color are disjoint.
The order on Nat labels can be chosen by renaming the original colors. -/
def Before (e f : Swap V) : Prop :=
  e.color ≤ f.color ∧ (e.color = f.color →
    e.left ≠ f.left ∧ e.left ≠ f.right ∧ e.right ≠ f.left ∧ e.right ≠ f.right)

def verticesOf (s : List (Swap V)) (x : V) : List V :=
  x :: (itinerary s x).map Move.finish

def colorsOf (s : List (Swap V)) (x : V) : List Nat :=
  (itinerary s x).map Move.color

theorem verticesOf_length (s : List (Swap V)) (x : V) :
    (verticesOf s x).length = (itinerary s x).length + 1 := by
  simp [verticesOf]

private theorem valid_move (G : Graph V) (e : Swap V) (h : Valid G e)
    (x : V) (hm : e.next x ≠ x) :
    G.adj x (e.next x) = true ∧ G.color x (e.next x) = e.color := by
  by_cases a : x = e.left
  · subst x
    simpa [next] using h
  by_cases b : x = e.right
  · subst x
    exact ⟨by simpa [next,a] using G.flip h.1,
      by simpa [next,a,G.color_symm e.right e.left] using h.2⟩
  exact False.elim (hm (by simp [next,a,b]))

theorem graph_walk_and_colors (G : Graph V) (s : List (Swap V)) (x : V)
    (h : ∀ e ∈ s, Valid G e) :
    G.walk (verticesOf s x) ∧ G.pathColors (verticesOf s x) = colorsOf s x := by
  induction s generalizing x with
  | nil => simp [verticesOf,colorsOf,itinerary,Graph.walk,Graph.pathColors]
  | cons e s ih =>
    have ht := ih (e.next x) (fun f hf => h f (List.mem_cons_of_mem _ hf))
    by_cases id : x = e.next x
    · simpa only [verticesOf,colorsOf,itinerary,if_pos id,← id] using ht
    · have hmove := valid_move G e (h e (by simp)) x (Ne.symm id)
      obtain ⟨hwalk,hcolors⟩ := ht
      simp only [verticesOf,colorsOf,itinerary,if_neg id,List.map_cons,Graph.walk,Graph.pathColors]
      exact ⟨⟨hmove.1,hwalk⟩,by
        rw [hmove.2]
        simpa [verticesOf,colorsOf] using congrArg (List.cons e.color) hcolors⟩

theorem color_in_schedule {s : List (Swap V)} {x : V} {c : Nat}
    (h : c ∈ colorsOf s x) : ∃ e ∈ s, e.color = c := by
  induction s generalizing x with
  | nil => simp [colorsOf,itinerary] at h
  | cons e s ih =>
    by_cases still : x = e.next x
    · simp only [colorsOf,itinerary,if_pos still] at h
      obtain ⟨f,hf,he⟩ := ih h
      exact ⟨f,List.mem_cons_of_mem _ hf,he⟩
    · simp only [colorsOf,itinerary,if_neg still,List.map_cons,List.mem_cons] at h
      rcases h with he | ht
      · exact ⟨e,by simp,he.symm⟩
      · obtain ⟨f,hf,he⟩ := ih ht
        exact ⟨f,List.mem_cons_of_mem _ hf,he⟩

private theorem color_absent_at_endpoint (e : Swap V) (s : List (Swap V)) (x : V)
    (hx : x = e.left ∨ x = e.right) (hs : s.Pairwise Before)
    (h : ∀ f ∈ s, e.Before f) : e.color ∉ colorsOf s x := by
  induction s with
  | nil => simp [colorsOf,itinerary]
  | cons f s ih =>
    have hh := List.pairwise_cons.mp hs
    have ef := h f (by simp)
    by_cases c : e.color = f.color
    · have ds := ef.2 c
      have l : x ≠ f.left := by
        rcases hx with h₁ | h₂
        · simpa [h₁] using ds.1
        · simpa [h₂] using ds.2.2.1
      have r : x ≠ f.right := by
        rcases hx with h₁ | h₂
        · simpa [h₁] using ds.2.1
        · simpa [h₂] using ds.2.2.2
      have stay : f.next x = x := by simp [next,l,r]
      simpa only [colorsOf,itinerary,stay,if_pos rfl] using
        ih hh.2 (fun p hp => h p (List.mem_cons_of_mem _ hp))
    · intro he
      obtain ⟨p,hp,heq⟩ := color_in_schedule he
      rcases List.mem_cons.mp hp with rfl | hr
      · exact c heq.symm
      · have ge := (hh.1 p hr).1
        have le := ef.1
        omega

theorem colorsOf_nodup (s : List (Swap V)) (x : V) (hs : s.Pairwise Before) :
    (colorsOf s x).Nodup := by
  induction s generalizing x with
  | nil => simp [colorsOf,itinerary]
  | cons e s ih =>
    have ht := List.pairwise_cons.mp hs
    by_cases stay : x = e.next x
    · simpa only [colorsOf,itinerary,if_pos stay] using ih (e.next x) ht.2
    · have hx : e.next x = e.left ∨ e.next x = e.right := by
        by_cases xl : x = e.left
        · exact Or.inr (by simp [next,xl])
        · by_cases xr : x = e.right
          · exact Or.inl (by simp [next,xl,xr])
          · exact False.elim (stay (by simp [next,xl,xr]))
      have abs := color_absent_at_endpoint e s (e.next x) hx ht.2 ht.1
      simp only [colorsOf,itinerary,if_neg stay,List.map_cons,List.nodup_cons]
      exact ⟨abs, ih (e.next x) ht.2⟩

/-- A real ordered exchange produces a rainbow walk, not necessarily a simple path. -/
theorem rainbow_walk_of_schedule (G : Graph V) (s : List (Swap V)) (x : V)
    (hr : ∀ e ∈ s, Valid G e) (hs : s.Pairwise Before) :
    G.walk (verticesOf s x) ∧ (G.pathColors (verticesOf s x)).Nodup := by
  obtain ⟨w,c⟩ := graph_walk_and_colors G s x hr
  exact ⟨w, c ▸ colorsOf_nodup s x hs⟩


/-- Before any exchange touching this vertex the chip remains there. -/
theorem waits_prefix (S : List (Swap V)) (x : V)
    (wait : ∀ e ∈ S, e.next x = x) :
    position S x = x ∧ itinerary S x = [] := by
  induction S with
  | nil => simp [position,itinerary]
  | cons e S ih =>
    have he := wait e (by simp)
    have ht := ih (fun f hf => wait f (List.mem_cons_of_mem _ hf))
    simpa [position,itinerary,he] using ht

theorem itinerary_length_le_palette (S : List (Swap V)) (x : V)
    (ordered : S.Pairwise Before) (palette : List Nat)
    (covers : ∀ e ∈ S, e.color ∈ palette) :
    (itinerary S x).length ≤ palette.length := by
  have hn := colorsOf_nodup S x ordered
  have h := length_le_of_nodup_contained hn (r := palette) (by
    intro c hc
    obtain ⟨e,he,rfl⟩ := color_in_schedule hc
    exact covers e he)
  simpa [colorsOf] using h

theorem waits_then_short (S T : List (Swap V)) (x : V)
    (wait : ∀ e ∈ S, e.next x = x) (ordered : T.Pairwise Before)
    (palette : List Nat) (covers : ∀ e ∈ T, e.color ∈ palette) :
    (itinerary (S ++ T) x).length ≤ palette.length := by
  obtain ⟨hx,hw⟩ := waits_prefix S x wait
  rw [itinerary_append, hx, hw, List.nil_append]
  exact itinerary_length_le_palette T x ordered palette covers

theorem first_swap_then_short (e : Swap V) (S T : List (Swap V)) (x : V)
    (moves : e.next x ≠ x) (wait : ∀ f ∈ S, f.next (e.next x) = e.next x)
    (ordered : T.Pairwise Before) (palette : List Nat) (covers : ∀ f ∈ T, f.color ∈ palette) :
    (itinerary (e :: (S ++ T)) x).length ≤ 1 + palette.length := by
  have h := waits_then_short S T (e.next x) wait ordered palette covers
  simp only [itinerary, if_neg (Ne.symm moves), List.length_cons]
  omega

end Swap
end RainbowSix
