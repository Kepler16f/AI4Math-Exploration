import Std.Data.HashSet

/- Independent native replay with only the Lean standard library.
   Unlike H19Scan, this file does not by itself prove geometric completeness. -/
namespace F17.NumberPure
set_option maxRecDepth 100000
set_option maxHeartbeats 0
abbrev P := Int × Int
abbrev S := List P

def add (p q : P) : P := (p.1+q.1,p.2+q.2)
def sub (p q : P) : P := (p.1-q.1,p.2-q.2)
def dirs : S := [(1,0),(-1,0),(0,1),(0,-1)]

def os (s : S) : List S :=
 [s, s.map (fun (x,y) => (x,-y)), s.map (fun (x,y) => (-x,y)), s.map (fun (x,y) => (-x,-y)),
  s.map (fun (x,y) => (y,x)), s.map (fun (x,y) => (y,-x)),
  s.map (fun (x,y) => (-y,x)), s.map (fun (x,y) => (-y,-x))]

def ltP (p q : P) : Bool := p.1 < q.1 || (p.1 == q.1 && p.2 < q.2)
def leP (p q : P) : Bool := !ltP q p

def norm (s : S) : S :=
  let q := ((s.map Prod.fst).min?.getD 0,(s.map Prod.snd).min?.getD 0)
  (s.map (fun p => sub p q)).mergeSort leP

def canon (s : S) : S :=
  (os s).foldl (fun a t => let b := norm t; if List.lex b a ltP then b else a) (norm s)

def dedup {α : Type} [BEq α] [Hashable α] (xs : List α) : List α :=
  (Std.HashSet.ofList xs).toList

def appendFan (p : S) (orients : List S) : List S :=
  let bd := (dedup (p.flatMap (fun x => dirs.map (add x)))).filter (fun x => !p.contains x)
  orients.flatMap (fun q =>
    let ts := dedup (bd.flatMap (fun x => q.map (sub x)))
    ts.filterMap (fun t =>
      let q' := q.map (add t)
      if q'.all (fun x => !p.contains x) then some (q' ++ p) else none))

def grow (ps : List S) (q : S) : List S :=
  let orients := dedup ((os q).map norm)
  dedup ((ps.flatMap (fun p => (appendFan p orients).map canon)))

def frames (d : S) : List S :=
  let u : S := [(0,0)]
  let dd := grow [d] d
  let du := grow [d] u
  let ddd := grow dd d
  let ddu := dedup (grow dd u ++ grow du d)
  dedup (grow ddd u ++ grow ddu d)

def slots (f q : S) : List S :=
  let orients := dedup ((os q).map norm)
  orients.flatMap fun r =>
    let a := r.headD (0,0)
    f.filterMap fun b =>
      let t := sub b a
      let p := r.map (add t)
      if p.all f.contains then some p else none

def packs (rs : List S) : Nat → Bool
  | 0 => true
  | k+1 =>
      let rec see : List S → Bool
        | [] => false
        | s::ss =>
            packs (ss.filter (fun r => r.all (fun q => !s.contains q))) k || see ss
      see rs

def has (f q : S) (k : Nat) : Bool := packs (slots f q) k

def d31 : S := [(0,0),(0,1),(0,2),(1,2),(1,3),(2,2)]
def u31 : S := [(0,0),(0,1),(0,2),(0,3),(1,0),(2,0)]
def v31 : S := [(0,0),(0,1),(1,1),(1,2),(2,1),(3,1)]
def d107 : S := [(0,1),(1,0),(1,1),(1,2),(1,3),(2,1)]
def u107 : S := [(0,0),(0,1),(0,2),(0,3),(1,1),(2,1)]
def p107 : S := [(0,1),(1,0),(1,1),(1,2),(1,3),(2,1),(3,1)]
def i5 : S := [(0,0),(0,1),(0,2),(0,3),(0,4)]
def s4 : S := [(0,0),(0,1),(1,1),(1,2)]

def pass31 (f : S) : Bool := !has f v31 3 || !has f u31 3

def exact2 (f q : S) : Bool := has f q 2 && !has f q 3

def pass107 (f : S) : Bool :=
  !(has f p107 2 && has f u107 3) || exact2 f v31 || exact2 f i5 || exact2 f s4

theorem replay107 : let fs := frames d107; fs.length = 14183 ∧ fs.all pass107 = true := by
  native_decide
#print axioms replay107

end F17.NumberPure
