t 1
task tf(p: real) returns (q: real)
  ensures q == sf(p)
spec fun sf(a: real): real = a
{
  q := p;
}
