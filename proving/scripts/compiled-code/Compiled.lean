-- Written by diesis from compiled code. Changes by hand do not last: a test compares this file with the code.
import Dotnet

/-- `struct Diesis.Samples.Money` -/
structure Compiled.Diesis.Samples.Money where
  Amount : BitVec 32
  Kind : BitVec 8
  _uses : BitVec 8

/-- `class Diesis.Samples.Register`. Nothing is said here about: Owner (the type object) -/
structure Compiled.Diesis.Samples.Register where
  _total : BitVec 32
  _count : BitVec 32
  _open : Bool
  _last : BitVec 16
  _seen : BitVec 64
  _tip : Compiled.Diesis.Samples.Money
  Limit : BitVec 32

/-- `struct Diesis.Samples.Whole.Range` -/
structure Compiled.Diesis.Samples.Whole.Range where
  Length : BitVec 32

/-- `class Diesis.Samples.Basket` -/
structure Compiled.Diesis.Samples.Basket where
  _prices : Array (BitVec 32)
  _used : BitVec 32
  _total : BitVec 64

/-- `class Diesis.Samples.Stack<int>` -/
structure Compiled.Diesis.Samples.Stack_of_int where
  _items : Array (BitVec 32)
  _count : BitVec 32

/-- `int Diesis.Samples.Integers.Sign(int x)` -/
def Compiled.Diesis.Samples.Integers.Sign (x : BitVec 32) : Dotnet.Outcome (BitVec 32) :=
  .value (if (0#32).slt x then 1#32
          else if x.slt 0#32 then 4294967295#32
          else 0#32)

/-- `bool Diesis.Samples.Integers.XorBool(bool a, bool b)` -/
def Compiled.Diesis.Samples.Integers.XorBool (a b : Bool) : Dotnet.Outcome Bool :=
  .value (!(decide (a = b)))

/-- `void Diesis.Samples.Integers.Require(int x)` -/
def Compiled.Diesis.Samples.Integers.Require (x : BitVec 32) : Dotnet.Outcome Unit :=
  if x.slt 0#32 then .throws .invalidOperation
  else .value ()

/-- `int Diesis.Samples.Integers.Guarded(int x)` -/
def Compiled.Diesis.Samples.Integers.Guarded (x : BitVec 32) : Dotnet.Outcome (BitVec 32) :=
  (Compiled.Diesis.Samples.Integers.Require x).bind fun (_ : Unit) =>
    .value (x + 1#32)

/-- `bool System.Int32.IsNegative(int value)` -/
def Compiled.System.Int32.IsNegative (value : BitVec 32) : Dotnet.Outcome Bool :=
  .value (value.slt 0#32)

/-- `void System.ArgumentOutOfRangeException.ThrowNegative(int value, string paramName)` -/
def Compiled.System.ArgumentOutOfRangeException.ThrowNegative_of_int (_value : BitVec 32) : Dotnet.Outcome Unit :=
  .throws .argumentOutOfRange

/-- `void System.ArgumentOutOfRangeException.ThrowIfNegative(int value, string paramName)` -/
def Compiled.System.ArgumentOutOfRangeException.ThrowIfNegative_of_int (value : BitVec 32) : Dotnet.Outcome Unit :=
  (Compiled.System.Int32.IsNegative value).bind fun (r1 : Bool) =>
    if r1 then Compiled.System.ArgumentOutOfRangeException.ThrowNegative_of_int value
    else .value ()

/-- `int Diesis.Samples.Integers.Named(int value, string name)` -/
def Compiled.Diesis.Samples.Integers.Named (value : BitVec 32) : Dotnet.Outcome (BitVec 32) :=
  (Compiled.System.ArgumentOutOfRangeException.ThrowIfNegative_of_int value).bind fun (_ : Unit) =>
    .value (value.sdiv 2#32)

/-- `new Diesis.Samples.Register(int limit)` -/
def Compiled.Diesis.Samples.Register.new_int (limit : BitVec 32) : Dotnet.Outcome Compiled.Diesis.Samples.Register :=
  .value {
    _total := 0#32,
    _count := 0#32,
    _open := true,
    _last := 0#16,
    _seen := 0#64,
    _tip := { Amount := 0#32, Kind := 0#8, _uses := 0#8 },
    Limit := limit }

/-- `new Diesis.Samples.Register(int limit, int start)` -/
def Compiled.Diesis.Samples.Register.new_int_int (limit start : BitVec 32) : Dotnet.Outcome Compiled.Diesis.Samples.Register :=
  (Compiled.Diesis.Samples.Register.new_int limit).bind fun (r1 : Compiled.Diesis.Samples.Register) =>
    .value { r1 with _total := start }

/-- `int Diesis.Samples.Register.get_Total()` -/
def Compiled.Diesis.Samples.Register.get_Total (self : Compiled.Diesis.Samples.Register) : Dotnet.Outcome (BitVec 32) :=
  .value self._total

/-- `bool Diesis.Samples.Register.get_IsOpen()` -/
def Compiled.Diesis.Samples.Register.get_IsOpen (self : Compiled.Diesis.Samples.Register) : Dotnet.Outcome Bool :=
  .value self._open

/-- `bool Diesis.Samples.Register.Add(int price)` -/
def Compiled.Diesis.Samples.Register.Add (self : Compiled.Diesis.Samples.Register) (price : BitVec 32) : Dotnet.Outcome (Bool × Compiled.Diesis.Samples.Register) :=
  if self._open && (!(price.slt 0#32)) then
    if self._total.saddOverflow price then .throws .overflow
    else
      let v1 : BitVec 32 := self._total + price
      if self.Limit.slt v1 then .throws .invalidOperation
      else .value (true, { self with _total := v1, _count := self._count + 1#32 })
  else .value (false, self)

/-- `int Diesis.Samples.Register.Average()` -/
def Compiled.Diesis.Samples.Register.Average (self : Compiled.Diesis.Samples.Register) : Dotnet.Outcome (BitVec 32) :=
  if self._count = 0#32 then .value 0#32
  else if self._total.sdivOverflow self._count then .throws .overflow
  else .value (self._total.sdiv self._count)

/-- `void Diesis.Samples.Register.Close()` -/
def Compiled.Diesis.Samples.Register.Close (self : Compiled.Diesis.Samples.Register) : Dotnet.Outcome Compiled.Diesis.Samples.Register :=
  .value { self with _open := false, _last := 122#16 }

/-- `void Diesis.Samples.Register.Reset(int limit)` -/
def Compiled.Diesis.Samples.Register.Reset (self : Compiled.Diesis.Samples.Register) (limit : BitVec 32) : Dotnet.Outcome Compiled.Diesis.Samples.Register :=
  let v1 : Compiled.Diesis.Samples.Register := { self with Limit := limit }
  if limit = 0#32 then .value v1
  else
    (Compiled.Diesis.Samples.Register.Close v1).bind fun (r1 : Compiled.Diesis.Samples.Register) =>
      .value { r1 with _total := r1.Limit }

/-- `void Diesis.Samples.Register.Mark(ulong bits)` -/
def Compiled.Diesis.Samples.Register.Mark (self : Compiled.Diesis.Samples.Register) (bits : BitVec 64) : Dotnet.Outcome Compiled.Diesis.Samples.Register :=
  .value { self with _last := (self._last.setWidth 32 + 1#32).setWidth 16, _seen := self._seen ||| bits }

/-- `bool Diesis.Samples.Register.Saw(int bit)` -/
def Compiled.Diesis.Samples.Register.Saw (self : Compiled.Diesis.Samples.Register) (bit : BitVec 32) : Dotnet.Outcome Bool :=
  .value (!(decide (((self._seen >>> (bit &&& 63#32)) &&& 1#64) = 0#64)))

/-- One round of loop 1 in `void Diesis.Samples.Register.Fill(int price, int times)` -/
def Compiled.Diesis.Samples.Register.Fill.loop1 (times price x1 _total _count : BitVec 32) (_open : Bool) (_last : BitVec 16) (_seen : BitVec 64) (Amount : BitVec 32) (Kind _uses : BitVec 8) (Limit : BitVec 32) : Dotnet.Outcome (Dotnet.Step (BitVec 32 × BitVec 32 × BitVec 32 × Bool × BitVec 16 × BitVec 64 × BitVec 32 × BitVec 8 × BitVec 8 × BitVec 32) Compiled.Diesis.Samples.Register) :=
  let v1 : Compiled.Diesis.Samples.Register :=
    {
      _total := _total,
      _count := _count,
      _open := _open,
      _last := _last,
      _seen := _seen,
      _tip := { Amount := Amount, Kind := Kind, _uses := _uses },
      Limit := Limit }
  if x1.slt (times.srem 8#32) then
    (Compiled.Diesis.Samples.Register.Add v1 price).bind fun (r1 : Bool × Compiled.Diesis.Samples.Register) =>
      .value (.next (x1 + 1#32, r1.2._total, r1.2._count, r1.2._open, r1.2._last, r1.2._seen, r1.2._tip.Amount, r1.2._tip.Kind, r1.2._tip._uses, r1.2.Limit))
  else .value (.done v1)

/-- `void Diesis.Samples.Register.Fill(int price, int times)` -/
def Compiled.Diesis.Samples.Register.Fill (self : Compiled.Diesis.Samples.Register) (price times : BitVec 32) : Dotnet.Outcome Compiled.Diesis.Samples.Register :=
  Dotnet.loop (fun (s : BitVec 32 × BitVec 32 × BitVec 32 × Bool × BitVec 16 × BitVec 64 × BitVec 32 × BitVec 8 × BitVec 8 × BitVec 32) =>
     Compiled.Diesis.Samples.Register.Fill.loop1 times price s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2.2.2) (0#32, self._total, self._count, self._open, self._last, self._seen, self._tip.Amount, self._tip.Kind, self._tip._uses, self.Limit)

/-- One round of loop 1 in `void Diesis.Samples.Register.Drain()` -/
def Compiled.Diesis.Samples.Register.Drain.loop1 (_open : Bool) (_last : BitVec 16) (_seen : BitVec 64) (Amount : BitVec 32) (Kind _uses : BitVec 8) (Limit _count _total : BitVec 32) : Dotnet.Outcome (Dotnet.Step (BitVec 32 × BitVec 32) Compiled.Diesis.Samples.Register) :=
  if (0#32).slt _count then
    let v1 : BitVec 32 := _count - 100000000#32
    .value (.next (v1, v1))
  else
    .value (.done {
       _total := _total,
       _count := _count,
       _open := _open,
       _last := _last,
       _seen := _seen,
       _tip := { Amount := Amount, Kind := Kind, _uses := _uses },
       Limit := Limit })

/-- `void Diesis.Samples.Register.Drain()` -/
def Compiled.Diesis.Samples.Register.Drain (self : Compiled.Diesis.Samples.Register) : Dotnet.Outcome Compiled.Diesis.Samples.Register :=
  Dotnet.loop (fun (s : BitVec 32 × BitVec 32) =>
     Compiled.Diesis.Samples.Register.Drain.loop1 self._open self._last self._seen self._tip.Amount self._tip.Kind self._tip._uses self.Limit s.1 s.2) (self._count, self._total)

/-- `void Diesis.Samples.Money.Add(int x)` -/
def Compiled.Diesis.Samples.Money.Add (self : Compiled.Diesis.Samples.Money) (x : BitVec 32) : Dotnet.Outcome Compiled.Diesis.Samples.Money :=
  .value { self with Amount := self.Amount + x, _uses := (self._uses.setWidth 32 + 1#32).setWidth 8 }

/-- `void Diesis.Samples.Register.Bump(int& x)` -/
def Compiled.Diesis.Samples.Register.Bump (x : BitVec 32) : Dotnet.Outcome (BitVec 32) :=
  .value (x + 1#32)

/-- `void Diesis.Samples.Register.Tip(int x)` -/
def Compiled.Diesis.Samples.Register.Tip (self : Compiled.Diesis.Samples.Register) (x : BitVec 32) : Dotnet.Outcome Compiled.Diesis.Samples.Register :=
  (Compiled.Diesis.Samples.Money.Add self._tip x).bind fun (r1 : Compiled.Diesis.Samples.Money) =>
    (Compiled.Diesis.Samples.Register.Bump self._count).bind fun (r2 : BitVec 32) =>
      .value { self with _count := r2, _tip := r1 }

/-- `Diesis.Samples.Money Diesis.Samples.Register.Tips()` -/
def Compiled.Diesis.Samples.Register.Tips (self : Compiled.Diesis.Samples.Register) : Dotnet.Outcome Compiled.Diesis.Samples.Money :=
  .value { Amount := self._tip.Amount + 1#32, Kind := self._tip.Kind, _uses := self._tip._uses }

/-- `int Diesis.Samples.Register.Same()` -/
def Compiled.Diesis.Samples.Register.Same (self : Compiled.Diesis.Samples.Register) : Dotnet.Outcome (BitVec 32 × Compiled.Diesis.Samples.Register) :=
  (Compiled.Diesis.Samples.Register.Mark self 0#64).bind fun (r1 : Compiled.Diesis.Samples.Register) =>
    .value (if self._count = r1._count then 1#32
            else 0#32, r1)

/-- `void Diesis.Samples.Register.KeepAll()` -/
def Compiled.Diesis.Samples.Register.KeepAll (_self : Compiled.Diesis.Samples.Register) : Dotnet.Outcome Unit :=
  .value ()

/-- `new Diesis.Samples.Basket(int most)` -/
def Compiled.Diesis.Samples.Basket.new_int (most : BitVec 32) : Dotnet.Outcome Compiled.Diesis.Samples.Basket :=
  let v1 : BitVec 32 := most &&& 7#32
  if v1.slt 0#32 then .throws .overflow
  else .value { _prices := Array.replicate v1.toNat 0#32, _used := 0#32, _total := 0#64 }

/-- `new Diesis.Samples.Basket()` -/
def Compiled.Diesis.Samples.Basket.new : Dotnet.Outcome Compiled.Diesis.Samples.Basket :=
  Compiled.Diesis.Samples.Basket.new_int 4#32

/-- `long Diesis.Samples.Basket.get_Total()` -/
def Compiled.Diesis.Samples.Basket.get_Total (self : Compiled.Diesis.Samples.Basket) : Dotnet.Outcome (BitVec 64) :=
  .value self._total

/-- `int Diesis.Samples.Basket.get_Count()` -/
def Compiled.Diesis.Samples.Basket.get_Count (self : Compiled.Diesis.Samples.Basket) : Dotnet.Outcome (BitVec 32) :=
  .value self._used

/-- One round of loop 1 in `void Diesis.Samples.Basket.Add(int price)` -/
def Compiled.Diesis.Samples.Basket.Add.loop1 (_used : BitVec 32) (_prices : Array (BitVec 32)) (price : BitVec 32) (_total : BitVec 64) (x1 : BitVec 32) (x2 : Array (BitVec 32)) : Dotnet.Outcome (Dotnet.Step (BitVec 32 × Array (BitVec 32)) Compiled.Diesis.Samples.Basket) :=
  if x1.slt _used then
    if x1.toNat < _prices.size then
      if x1.toNat < x2.size then .value (.next (x1 + 1#32, x2.setIfInBounds x1.toNat (_prices.getD x1.toNat 0#32)))
      else .throws .indexOutOfRange
    else .throws .indexOutOfRange
  else if _used.toNat < x2.size then
    .value (.done {
       _prices := x2.setIfInBounds _used.toNat price,
       _used := _used + 1#32,
       _total := _total + price.signExtend 64 })
  else .throws .indexOutOfRange

/-- `void Diesis.Samples.Basket.Add(int price)` -/
def Compiled.Diesis.Samples.Basket.Add (self : Compiled.Diesis.Samples.Basket) (price : BitVec 32) : Dotnet.Outcome Compiled.Diesis.Samples.Basket :=
  if self._used = BitVec.ofNat 32 self._prices.size then
    let v1 : BitVec 32 := (self._used * 2#32) + 1#32
    if v1.slt 0#32 then .throws .overflow
    else
      Dotnet.loop (fun (s : BitVec 32 × Array (BitVec 32)) =>
         Compiled.Diesis.Samples.Basket.Add.loop1 self._used self._prices price self._total s.1 s.2) (0#32, Array.replicate v1.toNat 0#32)
  else if self._used.toNat < self._prices.size then
    .value {
      _prices := self._prices.setIfInBounds self._used.toNat price,
      _used := self._used + 1#32,
      _total := self._total + price.signExtend 64 }
  else .throws .indexOutOfRange

/-- One round of loop 1 in `long Diesis.Samples.Basket.Afresh()` -/
def Compiled.Diesis.Samples.Basket.Afresh.loop1 (_used : BitVec 32) (_prices : Array (BitVec 32)) (x1 : BitVec 32) (x2 : BitVec 64) : Dotnet.Outcome (Dotnet.Step (BitVec 32 × BitVec 64) (BitVec 64)) :=
  if x1.slt _used then
    if x1.toNat < _prices.size then .value (.next (x1 + 1#32, x2 + (_prices.getD x1.toNat 0#32).signExtend 64))
    else .throws .indexOutOfRange
  else .value (.done x2)

/-- `long Diesis.Samples.Basket.Afresh()` -/
def Compiled.Diesis.Samples.Basket.Afresh (self : Compiled.Diesis.Samples.Basket) : Dotnet.Outcome (BitVec 64) :=
  Dotnet.loop (fun (s : BitVec 32 × BitVec 64) =>
     Compiled.Diesis.Samples.Basket.Afresh.loop1 self._used self._prices s.1 s.2) (0#32, 0#64)

/-- `void Diesis.Samples.Basket.Clear()` -/
def Compiled.Diesis.Samples.Basket.Clear (_self : Compiled.Diesis.Samples.Basket) : Dotnet.Outcome Compiled.Diesis.Samples.Basket :=
  .value { _prices := Array.replicate (1#32).toNat 0#32, _used := 0#32, _total := 0#64 }

/-- `int Diesis.Samples.Basket.Old()` -/
def Compiled.Diesis.Samples.Basket.Old (self : Compiled.Diesis.Samples.Basket) : Dotnet.Outcome (BitVec 32 × Compiled.Diesis.Samples.Basket) :=
  if (0#32).toNat < self._prices.size then
    let v1 : Array (BitVec 32) := Array.replicate (3#32).toNat 0#32
    if (1#32).toNat < v1.size then .value ((self._prices.setIfInBounds (0#32).toNat (self._prices.getD (0#32).toNat 0#32 + 1#32)).getD (0#32).toNat 0#32, { self with _prices := v1.setIfInBounds (1#32).toNat 7#32 })
    else .throws .indexOutOfRange
  else .throws .indexOutOfRange

/-- One round of loop 1 in `int Diesis.Samples.Basket.Largest()` -/
def Compiled.Diesis.Samples.Basket.Largest.loop1 (_prices : Array (BitVec 32)) (x1 x2 : BitVec 32) : Dotnet.Outcome (Dotnet.Step (BitVec 32 × BitVec 32) (BitVec 32)) :=
  if x1.slt (BitVec.ofNat 32 _prices.size) then
    if x1.toNat < _prices.size then
      let v1 : BitVec 32 := _prices.getD x1.toNat 0#32
      .value (.next (x1 + 1#32, if x2.slt v1 then v1
                                else x2))
    else .throws .indexOutOfRange
  else .value (.done x2)

/-- `int Diesis.Samples.Basket.Largest()` -/
def Compiled.Diesis.Samples.Basket.Largest (self : Compiled.Diesis.Samples.Basket) : Dotnet.Outcome (BitVec 32) :=
  Dotnet.loop (fun (s : BitVec 32 × BitVec 32) =>
     Compiled.Diesis.Samples.Basket.Largest.loop1 self._prices s.1 s.2) (0#32, 0#32)

/-- `int Diesis.Samples.Basket.OfThree(int a, int b)` -/
def Compiled.Diesis.Samples.Basket.OfThree (a b : BitVec 32) : Dotnet.Outcome (BitVec 32) :=
  (Compiled.Diesis.Samples.Basket.new_int 0#32).bind fun (r1 : Compiled.Diesis.Samples.Basket) =>
    (Compiled.Diesis.Samples.Basket.Add r1 a).bind fun (r2 : Compiled.Diesis.Samples.Basket) =>
      (Compiled.Diesis.Samples.Basket.Add r2 b).bind fun (r3 : Compiled.Diesis.Samples.Basket) =>
        (Compiled.Diesis.Samples.Basket.Add r3 1#32).bind fun (r4 : Compiled.Diesis.Samples.Basket) =>
          (Compiled.Diesis.Samples.Basket.Afresh r4).bind fun (r5 : BitVec 64) =>
            .value (r5.setWidth 32)

/-- `int Diesis.Samples.Either.Of(bool first, int a, int b)` -/
def Compiled.Diesis.Samples.Either.Of_of_int (first : Bool) (a b : BitVec 32) : Dotnet.Outcome (BitVec 32) :=
  .value (if first then a
          else b)

/-- `short Diesis.Samples.Either.Of(bool first, short a, short b)` -/
def Compiled.Diesis.Samples.Either.Of_of_short (first : Bool) (a b : BitVec 16) : Dotnet.Outcome (BitVec 16) :=
  .value (if first then a
          else b)

/-- `int Diesis.Samples.Generics.EitherOf(int x, short y)` -/
def Compiled.Diesis.Samples.Generics.EitherOf (x : BitVec 32) (y : BitVec 16) : Dotnet.Outcome (BitVec 32) :=
  let v1 : BitVec 32 := y.signExtend 32
  (Compiled.Diesis.Samples.Either.Of_of_int ((3#32).slt x) x v1).bind fun (r1 : BitVec 32) =>
    (Compiled.Diesis.Samples.Either.Of_of_short ((3#32).slt v1) y 4#16).bind fun (r2 : BitVec 16) =>
      .value (r1 + r2.signExtend 32)

/-- `new Diesis.Samples.Stack<int>(int room)` -/
def Compiled.Diesis.Samples.Stack_of_int.new (room : BitVec 32) : Dotnet.Outcome Compiled.Diesis.Samples.Stack_of_int :=
  let v1 : BitVec 32 := room &&& 15#32
  if v1.slt 0#32 then .throws .overflow
  else .value { _items := Array.replicate v1.toNat 0#32, _count := 0#32 }

/-- `bool Diesis.Samples.Stack<int>.TryPush(int item)` -/
def Compiled.Diesis.Samples.Stack_of_int.TryPush (self : Compiled.Diesis.Samples.Stack_of_int) (item : BitVec 32) : Dotnet.Outcome (Bool × Compiled.Diesis.Samples.Stack_of_int) :=
  if self._count.slt (BitVec.ofNat 32 self._items.size) then
    if self._count.toNat < self._items.size then .value (true, { _items := self._items.setIfInBounds self._count.toNat item, _count := self._count + 1#32 })
    else .throws .indexOutOfRange
  else .value (false, self)

/-- `int Diesis.Samples.Stack<int>.Pop()` -/
def Compiled.Diesis.Samples.Stack_of_int.Pop (self : Compiled.Diesis.Samples.Stack_of_int) : Dotnet.Outcome (BitVec 32 × Compiled.Diesis.Samples.Stack_of_int) :=
  if self._count = 0#32 then .throws .invalidOperation
  else
    let v1 : BitVec 32 := self._count - 1#32
    if v1.toNat < self._items.size then .value (self._items.getD v1.toNat 0#32, { self with _count := v1 })
    else .throws .indexOutOfRange

/-- `int Diesis.Samples.Generics.PushAndPop(int x, int room)` -/
def Compiled.Diesis.Samples.Generics.PushAndPop (x room : BitVec 32) : Dotnet.Outcome (BitVec 32) :=
  (Compiled.Diesis.Samples.Stack_of_int.new room).bind fun (r1 : Compiled.Diesis.Samples.Stack_of_int) =>
    (Compiled.Diesis.Samples.Stack_of_int.TryPush r1 x).bind fun (r2 : Bool × Compiled.Diesis.Samples.Stack_of_int) =>
      (Compiled.Diesis.Samples.Stack_of_int.TryPush r2.2 (x + 1#32)).bind fun (r3 : Bool × Compiled.Diesis.Samples.Stack_of_int) =>
        if r3.1 then
          (Compiled.Diesis.Samples.Stack_of_int.Pop r3.2).bind fun (r4 : BitVec 32 × Compiled.Diesis.Samples.Stack_of_int) =>
            .value (r4.1 - r4.2._count)
        else
          (Compiled.Diesis.Samples.Stack_of_int.Pop r3.2).bind fun (r5 : BitVec 32 × Compiled.Diesis.Samples.Stack_of_int) =>
            .value r5.1

/-- `ulong Diesis.Samples.Processors.UpperHalf(ulong a, ulong b)` -/
def Compiled.Diesis.Samples.Processors.UpperHalf (a b : BitVec 64) : Dotnet.Outcome (BitVec 64) :=
  .value (((a.setWidth 128 * b.setWidth 128) >>> 64#32).setWidth 64)

/-- `ulong Diesis.Samples.Processors.UpperHalfUnasked(ulong a, ulong b)` -/
def Compiled.Diesis.Samples.Processors.UpperHalfUnasked (a b : BitVec 64) : Dotnet.Outcome (BitVec 64) :=
  if Dotnet.Processor.bmi2X64 then .value (((a.setWidth 128 * b.setWidth 128) >>> 64#32).setWidth 64)
  else .throws (.other 162163155045192581945476307136427163538155131732256024020405464716027630990787967807342 /- System.PlatformNotSupportedException -/)

/-- `void Diesis.Samples.Helpers.SetBoth(int[] a, int[] b)` -/
def Compiled.Diesis.Samples.Helpers.SetBoth (a b : Array (BitVec 32)) : Dotnet.Outcome (Array (BitVec 32) × Array (BitVec 32)) :=
  if (0#32).toNat < a.size then
    if (0#32).toNat < b.size then .value (a.setIfInBounds (0#32).toNat 1#32, b.setIfInBounds (0#32).toNat 2#32)
    else .throws .indexOutOfRange
  else .throws .indexOutOfRange

/-- `void Diesis.Samples.Helpers.SetBoth(int[] a, int[] b)` for calls in which `a` and `b` are different places -/
def Compiled.Diesis.Samples.Helpers.SetBoth.when (a b : Array (BitVec 32)) (_apart : Dotnet.DifferentPlaces "a" "b") : Dotnet.Outcome (Array (BitVec 32) × Array (BitVec 32)) :=
  Compiled.Diesis.Samples.Helpers.SetBoth a b

/-- `int Diesis.Samples.Apart.BothAreNew()` -/
def Compiled.Diesis.Samples.Apart.BothAreNew : Dotnet.Outcome (BitVec 32) :=
  let v1 : Array (BitVec 32) := Array.replicate (1#32).toNat 0#32
  (Compiled.Diesis.Samples.Helpers.SetBoth v1 v1).bind fun (r1 : Array (BitVec 32) × Array (BitVec 32)) =>
    if (0#32).toNat < r1.1.size then .value (r1.1.getD (0#32).toNat 0#32)
    else .throws .indexOutOfRange

/-- `static readonly int[] Diesis.Samples.StaticFields.Days` -/
def Compiled.Diesis.Samples.StaticFields.Days : Array (BitVec 32) :=
  #[31#32, 28#32, 31#32, 30#32, 31#32, 30#32, 31#32, 31#32, 30#32, 31#32, 30#32, 31#32]

/-- `int Diesis.Samples.StaticFields.DaysIn(int month)` -/
def Compiled.Diesis.Samples.StaticFields.DaysIn (month : BitVec 32) : Dotnet.Outcome (BitVec 32) :=
  let v1 : BitVec 32 := month - 1#32
  if v1.ult (BitVec.ofNat 32 Compiled.Diesis.Samples.StaticFields.Days.size) then
    if v1.toNat < Compiled.Diesis.Samples.StaticFields.Days.size then .value (Compiled.Diesis.Samples.StaticFields.Days.getD v1.toNat 0#32)
    else .throws .indexOutOfRange
  else .value 0#32

/-- `static readonly int[] Diesis.Samples.StaticFields.Two` -/
def Compiled.Diesis.Samples.StaticFields.Two : Array (BitVec 32) :=
  #[7#32, 9#32]

/-- `int Diesis.Samples.StaticFields.AtOneOfTwo(int i)` -/
def Compiled.Diesis.Samples.StaticFields.AtOneOfTwo (i : BitVec 32) : Dotnet.Outcome (BitVec 32) :=
  let v1 : BitVec 32 := i &&& 1#32
  if v1.toNat < Compiled.Diesis.Samples.StaticFields.Two.size then .value (Compiled.Diesis.Samples.StaticFields.Two.getD v1.toNat 0#32 + BitVec.ofNat 32 Compiled.Diesis.Samples.StaticFields.Two.size)
  else .throws .indexOutOfRange

/-- `int Diesis.Samples.Overloads.Of(int x)` -/
def Compiled.Diesis.Samples.Overloads.Of_int (x : BitVec 32) : Dotnet.Outcome (BitVec 32) :=
  .value (x + 1#32)

/-- `int Diesis.Samples.Overloads.Of(uint x)` -/
def Compiled.Diesis.Samples.Overloads.Of_uint (x : BitVec 32) : Dotnet.Outcome (BitVec 32) :=
  .value (x + 2#32)

/-- `int Diesis.Samples.Overloads.Of(Diesis.Samples.Whole.Range x)` -/
def Compiled.Diesis.Samples.Overloads.Of_Diesis_Samples_Whole_Range (x : Compiled.Diesis.Samples.Whole.Range) : Dotnet.Outcome (BitVec 32) :=
  .value (x.Length + 8#32)

/-- `int Diesis.Samples.Overloads.OfOne(int x)` -/
def Compiled.Diesis.Samples.Overloads.OfOne (x : BitVec 32) : Dotnet.Outcome (BitVec 32) :=
  Compiled.Diesis.Samples.Overloads.Of_uint x

/-- `class Diesis.Samples.Payment` -/
structure Compiled.Diesis.Samples.Payment where
  Cents : BitVec 64
  Currency : Dotnet.Text

/-- `new Diesis.Samples.Payment(Diesis.Samples.Payment original)` -/
def Compiled.Diesis.Samples.Payment.new_Diesis_Samples_Payment (original : Compiled.Diesis.Samples.Payment) : Dotnet.Outcome Compiled.Diesis.Samples.Payment :=
  .value original

/-- `Diesis.Samples.Payment Diesis.Samples.Payment.<Clone>$()` -/
def Compiled.Diesis.Samples.Payment.«<Clone>$» (self : Compiled.Diesis.Samples.Payment) : Dotnet.Outcome Compiled.Diesis.Samples.Payment :=
  Compiled.Diesis.Samples.Payment.new_Diesis_Samples_Payment self

/-- `Diesis.Samples.Payment Diesis.Samples.Payment.Plus(Diesis.Samples.Payment other)` -/
def Compiled.Diesis.Samples.Payment.Plus (self other : Compiled.Diesis.Samples.Payment) : Dotnet.Outcome Compiled.Diesis.Samples.Payment :=
  if self.Currency = other.Currency then
    (Compiled.Diesis.Samples.Payment.«<Clone>$» self).bind fun (r1 : Compiled.Diesis.Samples.Payment) =>
      .value { r1 with Cents := self.Cents + other.Cents }
  else .throws .invalidOperation

/-- `Diesis.Samples.Payment Diesis.Samples.Texts.InDollars(Diesis.Samples.Payment p)` -/
def Compiled.Diesis.Samples.Texts.InDollars (p : Compiled.Diesis.Samples.Payment) : Dotnet.Outcome Compiled.Diesis.Samples.Payment :=
  (Compiled.Diesis.Samples.Payment.«<Clone>$» p).bind fun (r1 : Compiled.Diesis.Samples.Payment) =>
    .value { r1 with Currency := Dotnet.Text.of #[85#16, 83#16, 68#16] /- "USD" -/ }

/-- `int Diesis.Samples.Texts.Few(string code)` -/
def Compiled.Diesis.Samples.Texts.Few (code : Dotnet.Text) : Dotnet.Outcome (BitVec 32) :=
  if code = Dotnet.Text.of #[111#16, 110#16, 101#16] /- "one" -/ then .value 1#32
  else if code = Dotnet.Text.of #[116#16, 119#16, 111#16] /- "two" -/ then .value 2#32
  else if code = Dotnet.Text.of #[116#16, 104#16, 114#16, 101#16, 101#16] /- "three" -/ then .value 3#32
  else .throws .argument

/-- `System.Numerics.BigInteger Diesis.Samples.BigIntegers.Share(System.Numerics.BigInteger amount, int percent)` -/
def Compiled.Diesis.Samples.BigIntegers.Share (amount : Dotnet.BigInteger) (percent : BitVec 32) : Dotnet.Outcome Dotnet.BigInteger :=
  (Dotnet.BigInteger.mul amount (Dotnet.BigInteger.ofInt64 (percent.signExtend 64))).bind fun (r1 : Dotnet.BigInteger) =>
    Dotnet.BigInteger.div r1 (Dotnet.BigInteger.of 100)

/-- `System.Numerics.BigInteger Diesis.Samples.BigIntegers.OfBytes(byte[] a)` -/
def Compiled.Diesis.Samples.BigIntegers.OfBytes (a : Array (BitVec 8)) : Dotnet.Outcome Dotnet.BigInteger :=
  Dotnet.BigInteger.ofBytes a false false

/-- `System.Numerics.BigInteger Diesis.Samples.BigIntegers.OfBytes(byte[] a)` for calls in which every BigInteger made from bytes or by a shift has at most 2147483584 bits -/
def Compiled.Diesis.Samples.BigIntegers.OfBytes.when (a : Array (BitVec 8)) (_fit : Dotnet.BigIntegersFit) : Dotnet.Outcome Dotnet.BigInteger :=
  Compiled.Diesis.Samples.BigIntegers.OfBytes a

/-- `byte[] Diesis.Samples.BigIntegers.ToBytes(System.Numerics.BigInteger a)` -/
def Compiled.Diesis.Samples.BigIntegers.ToBytes (a : Dotnet.BigInteger) : Dotnet.Outcome (Array (BitVec 8)) :=
  .value (Dotnet.BigInteger.toBytes a false)

/-- `struct System.Nullable<int>` -/
structure Compiled.System.Nullable_of_int where
  hasValue : Bool
  value : BitVec 32

/-- What the properties of `interface Diesis.Samples.IRules` give. Nothing is said here about: Steps (an array or object that can change) -/
structure Compiled.Diesis.Samples.IRules where
  IsSale : Bool
  Rate : Dotnet.Decimal
  Closed : BitVec 32
  Bonus : Compiled.System.Nullable_of_int
  Name : Dotnet.Text
  Largest : BitVec 32
  Asked : BitVec 32
  Limit : BitVec 64

/-- `long System.Math.Min(long val1, long val2)` -/
def Compiled.System.Math.Min_long_long (val1 val2 : BitVec 64) : Dotnet.Outcome (BitVec 64) :=
  .value (if val2.slt val1 then val2
          else val1)

/-- `long Diesis.Samples.Interfaces.Capped(Diesis.Samples.IRules rules, long amount)` -/
def Compiled.Diesis.Samples.Interfaces.Capped (rules : Compiled.Diesis.Samples.IRules) (amount : BitVec 64) : Dotnet.Outcome (BitVec 64) :=
  if rules.IsSale then Compiled.System.Math.Min_long_long amount rules.Limit
  else .value amount

/-- `long Diesis.Samples.Interfaces.Capped(Diesis.Samples.IRules rules, long amount)` for calls in which the properties of every `Diesis.Samples.IRules`, and of the objects that they give, give the same whenever they are asked, from the beginning of the call on, throw nothing and change nothing -/
def Compiled.Diesis.Samples.Interfaces.Capped.when (rules : Compiled.Diesis.Samples.IRules) (amount : BitVec 64) (_steady : Dotnet.SteadyProperties "Diesis.Samples.IRules") : Dotnet.Outcome (BitVec 64) :=
  Compiled.Diesis.Samples.Interfaces.Capped rules amount

/-- `class Diesis.Samples.Stamp` -/
structure Compiled.Diesis.Samples.Stamp where
  Day : BitVec 32
  Value : BitVec 32

/-- `class Diesis.Samples.Tariff` -/
structure Compiled.Diesis.Samples.Tariff where
  Base : BitVec 32
  Asked : BitVec 32

/-- `class Diesis.Samples.NightTariff` -/
structure Compiled.Diesis.Samples.NightTariff where
  Base : BitVec 32
  Asked : BitVec 32
  Extra : BitVec 32
  Hour : BitVec 32

/-- `int Diesis.Samples.Overridden.FeeOf(Diesis.Samples.Tariff tariff)` -/
def Compiled.Diesis.Samples.Overridden.FeeOf (_tariff : Compiled.Diesis.Samples.Tariff) : Dotnet.Outcome (BitVec 32) :=
  .value 1#32

/-- `int Diesis.Samples.Overridden.FeeOf(Diesis.Samples.Tariff tariff)` for calls in which every `Diesis.Samples.Tariff` is of exactly this class and not of one derived from it -/
def Compiled.Diesis.Samples.Overridden.FeeOf.when (_tariff : Compiled.Diesis.Samples.Tariff) (_exact : Dotnet.ExactClass "Diesis.Samples.Tariff") : Dotnet.Outcome (BitVec 32) :=
  Compiled.Diesis.Samples.Overridden.FeeOf _tariff

/-- `int Diesis.Samples.Tariff.Price(int amount)` -/
def Compiled.Diesis.Samples.Tariff.Price (self : Compiled.Diesis.Samples.Tariff) (amount : BitVec 32) : Dotnet.Outcome (BitVec 32) :=
  .value (self.Base + amount)

/-- `int Diesis.Samples.NightTariff.Price(int amount)` -/
def Compiled.Diesis.Samples.NightTariff.Price (self : Compiled.Diesis.Samples.NightTariff) (amount : BitVec 32) : Dotnet.Outcome (BitVec 32) :=
  (Compiled.Diesis.Samples.Tariff.Price { Base := self.Base, Asked := self.Asked } amount).bind fun (r1 : BitVec 32) =>
    .value ((r1 * 2#32) + self.Hour)

/-- `int Diesis.Samples.Overridden.OfSealed(Diesis.Samples.NightTariff tariff, int amount)` -/
def Compiled.Diesis.Samples.Overridden.OfSealed (tariff : Compiled.Diesis.Samples.NightTariff) (amount : BitVec 32) : Dotnet.Outcome (BitVec 32) :=
  (Compiled.Diesis.Samples.NightTariff.Price tariff amount).bind fun (r1 : BitVec 32) =>
    .value (r1 + tariff.Extra)

/-- `T Diesis.Samples.Either.Of(bool first, T a, T b)` in a memory, for any class `T` -/
def Compiled.Diesis.Samples.Either.Of_of_any_T.inMemory (m : Dotnet.Memory) (_T : String) (first : BitVec 8) (a b : BitVec 64) : Dotnet.Outcome (Dotnet.End (BitVec 64)) :=
  if first.setWidth 32 = 0#32 then .value (.value b m)
  else .value (.value a m)

/-- `bool Diesis.Samples.OfAnyType.AreEqual(T a, T b)` in a memory, for any class `T` -/
def Compiled.Diesis.Samples.OfAnyType.AreEqual_of_any_T.inMemory (m : Dotnet.Memory) (T : String) (a b : BitVec 64) : Dotnet.Outcome (Dotnet.End (BitVec 8)) :=
  let v1 : Bool := decide (T = "string")
  let v2 : Bool := Dotnet.Memory.isBelow T ("System.IEquatable<" ++ T ++ ">")
  let v3 : Bool := decide (a = 0#64)
  let v4 : Bool := decide (b = 0#64)
  let v5 : Dotnet.End (BitVec 8) := .value 0#8 m
  let v6 : Dotnet.End (BitVec 8) :=
    .value (if v4 then 1#8
            else 0#8) m
  if v1 || (!v2) then
    if v1 || v2 then
      .value (.value (if m.sameText a b then 1#8
                      else 0#8) m)
    else if v3 then .value v6
    else if v4 then .value v5
    else if m.isOf a "string" then
      if a = b then .value (.value 1#8 m)
      else
        let v7 : BitVec 64 :=
          if v4 || (!(m.isOf b "string")) then 0#64
          else b
        if v7 = 0#64 then .value v5
        else
          let v8 : BitVec 32 := m.length a
          if v8 = m.length v7 then
            let v9 : BitVec 64 := (v8 * 2#32).setWidth 64
            if decide (v9 = 0#64) || (m.holds a 0#64 0#64 v9 && m.holds v7 0#64 0#64 v9) then
              .value (.value (if m.sameBytes a 0#64 0#64 v7 0#64 0#64 v9 then 1#8
                              else 0#8) m)
            else .value .lost
          else .value v5
    else m.unknown (BitVec 8) "virtual bool object.Equals(object)" (a, b)
  else if v3 then .value v6
  else if v4 then .value v5
  else m.unknown (BitVec 8) "virtual bool System.IEquatable<!T>.Equals(!T)" (T, a, b)

/-- `bool Diesis.Samples.OfAnyType.AreEqual(T a, T b)` in a memory, for any class `T` for calls in which no other thread writes to what the method reads, or reads what it writes, a thread that the method starts begins when the method has ended, and one that it waits for ends -/
def Compiled.Diesis.Samples.OfAnyType.AreEqual_of_any_T.inMemory.when (m : Dotnet.Memory) (T : String) (a b : BitVec 64) (_alone : Dotnet.OneThread) : Dotnet.Outcome (Dotnet.End (BitVec 8)) :=
  Compiled.Diesis.Samples.OfAnyType.AreEqual_of_any_T.inMemory m T a b

/-- `int[] Diesis.Samples.QueriesInOrder.Smallest(int[] values)` -/
def Compiled.Diesis.Samples.QueriesInOrder.Smallest (values : Array (BitVec 32)) : Dotnet.Outcome (Array (BitVec 32)) :=
  .value (Dotnet.sortBy BitVec.sle values values)
